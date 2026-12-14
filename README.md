# Morton–Silverman uniform boundedness

**This repository proves the [Morton–Silverman conjecture](MSPN/Target.lean#L27) in every projective dimension from Kawamata–Viehweg vanishing. The [proof is formalized in Lean 4.36.0](KVConditional.lean#L1766).**

AxiomMath has already [formalized and proved the required round-up form of Kawamata–Viehweg vanishing in Lean](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/AlgebraicGeometry/Vanishing/KawamataViehwegRoundUpSnc.lean#L104-L137). Our Lean theorem takes [a local transcription of that statement](KVConditional.lean#L932) as an explicit hypothesis, so the deduction can be checked without building the full MMP library.

## Verification

With [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build
```

The build checks that the only axioms used by `MSPN.KV.uniform_of_axiomMath` are `propext`, `Classical.choice` and `Quot.sound`.

[Third-party sources and licenses](vendor/README.md)
