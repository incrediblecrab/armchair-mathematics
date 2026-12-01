{
  "faithful": false,
  "refutes_paper": false,
  "known": true,
  "plausible_witness": true,
  "verdict": "misformalized",
  "paper_statement": "Conjecture 11.8. Let X be a separated scheme over a field k. Then HHk∗ (X) ≃ HHk∗ (inj(X))",
  "reason": "The extraction matches the conjecture in isolation but drops the scope set in §1 (Introduction, p. 6): “In Sections 7, 8, 9, 10 and 11 we work with locally Noetherian schemes.” The witness is affine, hence separated, over the field F₂, but its singleton indicators eₙ give a strictly increasing chain of ideals (e₁) ⊊ (e₁,e₂) ⊊ ⋯, so R is not Noetherian and its affine spectrum is not locally Noetherian. Thus ‘known’ means excluded by hypothesis, not previously recorded as a counterexample. On the scheme side, every (R ⊗_{F₂} R)-linear endomorphism of R is multiplication by its value at 1, so HH⁰ is R, countable by the (d,m) encoding. Each eₙ acts as zero or identity on an indecomposable module because it splits the module into two summands; the sole indecomposable on which it acts as identity is the evaluation module at n, which is injective because eₙR is a field factor. Since morphisms commute with each eₙ, arbitrary binary scalars on those evaluation modules and zero elsewhere give uncountably many distinct central families.",
  "check_next": "Check the distinction between a stalk and a neighborhood at eventual evaluation: the stalk is F₂, but every basic neighborhood D(f) of that point retains cofinitely many singleton indicators, so its coordinate ring still fails the ascending chain condition."
}
