#!/usr/bin/env python3
"""Small exact illustrations for M1 and M2, and checks for local regressions in print."""
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from subprocess import check_output
import re
import os

if not __debug__:
    raise RuntimeError("Run without Python optimization to keep checks enabled.")
os.chdir(Path(__file__).resolve().parents[1])


def lifted_columns():
    roots = (-1, 0, 1)
    # b, Tb, T^2 b in columns. T is diagonal and b has every entry one.
    b, tb, ttb = [[t**power for t in roots] for power in range(3)]
    a, d, g = b
    c, f, i = ttb
    x, y, z = tb
    determinant = a*(y*i-f*z) - x*(d*i-f*g) + c*(d*z-y*g)
    assert b == [1, 1, 1] and determinant == 2
    # Drop the last coordinate. A polynomial iterate combination supplies the kernel.
    q = lambda v: v[:2]
    kernel = [Fraction(u+v, 2) for u, v in zip(ttb, tb)]
    assert kernel == [0, 0, 1] and q(kernel) == [0, 0]
    assert q(tb) == [t*u for t, u in zip(roots[:2], q(b))]
    assert q(b)[0]*q(tb)[1] - q(b)[1]*q(tb)[0] == 1
    print("PASS  M1  Three scalar fibres, rank-one column, Krylov determinant 2")
    print("      Coordinate quotient example, kernel vector (T^2+T)b/2, projected determinant 1")


def primitives():
    # A model jump w = 1/2 on (-1,0) and 1 on (0,1). No cyclicity assertion.
    # G = w*y^h/h! on each side. The traces through order h-1 agree at zero.
    # Test the weak identity with phi = y^j*(1-y^2)^(h+1) on [-1,1].
    # All boundary derivatives of phi through order h vanish.
    def moment(degree):
        return Fraction(2+(-1)**degree, 2*(degree+1))
    total = 0
    for h in (1, 2, 3, 4):
        for j in range(5):
            direct, transferred = 0, 0
            for k in range(h+2):
                c = (-1)**k * comb(h+1, k)
                n = j + 2*k
                direct += c*moment(n)
                # phi^(h) times y^h / h!, with the integration by parts sign.
                if n >= h:
                    factor = Fraction(factorial(n), factorial(n-h)*factorial(h))
                    transferred += (-1)**h * c * factor * moment(n)
            assert direct == transferred and direct > 0
            total += 1
    print(f"PASS  M2  {total} exact weak derivative pairings for a model jump, h=1..4")
    print("      This is a one-dimensional illustration, with no assertion of cyclicity")


def printed():
    source = Path("manuscript.tex").read_text()
    text = " ".join(source.split())
    for phrase in (
        "closed complex polynomial span of the restricted columns",
        r"q_i^{-1}(q_i(\cM_i))=\cM_i",
        r"q_i(\cM_i)=\cM_{i+1}",
        r"\cM_N=E[\varnothing]=0",
        "the derivative is then weak and the equality holds almost everywhere",
        r"representative of \(G\in W^{h,\infty}\)",
        r"the same relative statement holds if, in addition,",
        r"\cite[v2, Proposition~4(b), p.~17]{DirrSchoenlein}",
        r"{DirrSchoenlein} recall that uniform",
        r"They cite Lemma~1 of Helmke",
        r"\sigma\longmapsto\min\{h-q,\sigma+1\}",
    ):
        assert phrase.lower() in text.lower(), phrase
    raw = check_output(["pdftotext", "-layout", "-enc", "UTF-8", "main.pdf", "-"]).decode()
    assert not re.search(r"[\x00-\x08\x0b\x0e-\x1f\ufffd]", raw)
    pages = [" ".join(p.split()) for p in raw.rstrip("\f").split("\f")]
    assert len(pages) == 56
    for page, phrase in (
        (2, "Proposition 4(b)"), (2, "recall that uniform"), (2, "They cite Lemma 1 of Helmke"),
        (29, "closed complex polynomial span"), (44, "equality holds almost everywhere"),
        (44, "holds classically"), (47, "Theorem 10.2."), (47, "(1) In"),
        (47, "(2) In"), (47, "for all finite p simultaneously."),
        (48, "bounded Borel"), (49, "bounded right inverse"),
    ):
        assert phrase in pages[page-1], (page, phrase)
    print("PASS  Source and PDF cues for M1-M3, recurrence, real hypothesis, 10.2 and conditioning")
    print("      Text checks do not verify a cited paper or any mathematical implication")


if __name__ == "__main__":
    lifted_columns()
    primitives()
    printed()
