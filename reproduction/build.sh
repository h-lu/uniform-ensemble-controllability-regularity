#!/bin/sh
# Compile from a fresh directory. Leave the logs for inspection.
set -eu
umask 077
cd "$(dirname "$0")"
mode=write_local_pdf
if [ "$#" -gt 0 ]
then
    if [ "$#" -ne 1 ] || [ "$1" != "--check" ]
    then
        echo "Usage: ./build.sh [--check]" >&2
        exit 2
    fi
    mode=check_against_local_pdf
fi
export SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1 TZ=UTC
export LC_ALL=C.UTF-8
mkdir -p build
run=$(mktemp -d build/run.XXXXXXXX)
mkdir "$run/tmp" "$run/texmf-var" "$run/texmf-config"
export TMPDIR="$PWD/$run/tmp" TEXMFVAR="$PWD/$run/texmf-var"
export TEXMFCONFIG="$PWD/$run/texmf-config"
# Use normal kpathsea packages without project-specific path overrides.
unset TEXINPUTS BIBINPUTS BSTINPUTS TEXMFOUTPUT TEXMF_OUTPUT_DIRECTORY
echo "Starting a clean pdfLaTeX build"
pass=1
while [ "$pass" -le 5 ]
do
    if ! pdflatex -no-shell-escape -interaction=nonstopmode -file-line-error \
        -halt-on-error -recorder -output-directory="$run" main.tex \
        > "$run/pass-$pass.txt" 2>&1
    then
        tail -60 "$run/pass-$pass.txt" >&2
        echo "Compilation failed. See $run/main.log" >&2
        exit 1
    fi
    if [ -f "$run/previous.aux" ] && cmp -s "$run/previous.aux" "$run/main.aux"
    then
        break
    fi
    cp "$run/main.aux" "$run/previous.aux"
    pass=$((pass + 1))
done
if [ "$pass" -gt 5 ]
then
    echo "The auxiliary data have not stabilized. See $run/main.log" >&2
    exit 1
fi
if grep -E '(^! |[Ww]arning:|Underfull \\[hv]box|Overfull \\[hv]box|Missing character:|Undefined control sequence|^.*LaTeX Error)' "$run/main.log"
then
    echo "The final TeX pass needs attention. See $run/main.log" >&2
    exit 1
fi
test -s "$run/main.pdf"
printf '%s\n' "$pass" > "$run/passes"
if [ "$mode" = write_local_pdf ]
then
    cp "$run/main.pdf" "$run/deliver.pdf"
    mv "$run/deliver.pdf" main.pdf
else
    cmp "$run/main.pdf" main.pdf
    echo "The clean build agrees byte for byte with main.pdf"
fi
printf '%s\n' "$run" > "$run/run-id"
mv "$run/run-id" build/latest-run.txt
printf 'Auxiliary data stable after %s passes\n' "$pass"
sed -n 's/^Output written on .*main.pdf (/Final PDF (/p' "$run/main.log"
sha256sum main.pdf

