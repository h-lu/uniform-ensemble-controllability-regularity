# Commutation of derivatives on test functions

[Commutation.lean](Commutation.lean) extracts the test-function argument from [Mario Ullrich, Lean-FunctionSpaces, SchwartzCutoff.lean](https://github.com/mario-ullrich/Lean-FunctionSpaces/blob/5eadda557e3db231987b9def755695b4a83a89d2/FunctionSpaces/Analysis/Fourier/SchwartzCutoff.lean). The upstream file is Apache-2.0. The [license](LICENSE), copyright header, explicit modification note and [exact source ranges and checksums](provenance.json) accompany the excerpt. The verified tree has no separate NOTICE. The excerpt removes the import of the Littlewood–Paley development, material on other spaces and all subsequent sections. The retained theorem bodies are unchanged.

The result used here is `TestFunction.lineDerivOp_iteratedLineDerivOp_comm`. The conversion to the frozen real partials, the vector-valued identity and the uniqueness argument in the ensemble modules use Mathlib directly. The scalar-only Sobolev classes of the source repository are unnecessary for those conversions.

