# Third-party sources

Only modules imported by the conditional proof are included. The upstream sources use the [Apache 2.0 license](LICENSE).

- [OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI) supplies `OAI/`. Files adapted for Lean 4.36.0 and Mathlib carry a modification notice.
- [AxiomMath Stacks](https://github.com/AxiomMath/Stacks/tree/ea58435651f8d008abd1b5ec5e534e75a56957bb) supplies `StacksCore/` and `StacksFrontier/`.
- [KVAdapter.lean](../KVAdapter.lean) and [KVConditional.lean](../KVConditional.lean) adapt excerpts from Stacks and [AxiomMath MMP](https://github.com/AxiomMath/MMP/tree/53e5ba1a99cff54a19cae10b910942ef991710e2).
