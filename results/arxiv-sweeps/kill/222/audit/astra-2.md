{
  "faithful": false,
  "refutes_paper": false,
  "known": true,
  "plausible_witness": true,
  "verdict": "misformalized",
  "paper_statement": "Conjecture 11.8. Let X be a separated scheme over a field k. Then HH_k^*(X) ≃ HH_k^*(inj(X))",
  "reason": "The case is excluded by scope, not recorded as a counterexample: §1 (Introduction, p. 6) says, “In Sections 7, 8, 9, 10 and 11 we work with locally Noetherian schemes.” The constant sequences make X an affine, hence separated, scheme over the field F₂, but the singleton idempotents eₙ give a strictly increasing chain of ideals (e₁) ⊊ (e₁,e₂) ⊊ ⋯, so R is not Noetherian and its affine spectrum is not locally Noetherian. On the scheme side, HH⁰ = End_{R⊗ₖR}(R) ≅ R is countable by the (d,m) encoding. On an indecomposable module each eₙ acts as zero or identity, so the action factors through one coordinate evaluation or, if all eₙ act as zero, through eventual evaluation; either way the module is one-dimensional over F₂. These evaluation fields are injective as R-modules because they are field localizations of R, and distinct ones have no nonzero maps between them. Thus even with the eventual component fixed at zero, the center has at least 2^{ℵ₀} elements, refuting only the unrestricted extraction.",
  "check_next": "For a replacement witness, verify that every point has a Noetherian affine neighbourhood. Having field stalks, as this witness does, is not enough."
}
