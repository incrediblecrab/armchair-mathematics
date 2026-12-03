# Leak audit: doubling subsets of ℓ₂ / Lang–Plaut packet

## Item-by-item review

**1. Framing and direction**
- *"Let P be the proposition: every doubling subset … admits a bi-Lipschitz embedding … Decide whether P holds: prove P or prove not-P."* The positive form comes first. This is how Lang–Plaut posed the question, so it is the natural way to state it. It suggests no direction.
- In the formal file, `answer_P` comes before `answer_notP`, both with `sorry`. The two are symmetric and the order is conventional. **No leak.**

**2. Background line**
- *"U. Lang and C. Plaut asked this question in 2001."* This names who asked, not who settled. It does not call the problem "open", "recently resolved" or "long-standing", and it cites no later work.
- It does let a solver recall the literature: Lafforgue–Naor for p > 2, Naor–Neiman, Gupta–Krauthgamer–Lee. That literature leans toward a negative answer by analogy. But this is background any expert would have from the bare problem, and the notes explicitly allow it. **No leak from the packet itself.**

**3. `DoublingAtMost S bound` as a separate declaration with an explicit constant**
- The packet defines a predicate parametrised by `bound`, while P only uses `∃ bound`. A suspicious solver might infer that the source artifact states something with an explicit numerical doubling constant.
- That inference fits both directions. A positive result would naturally read "λ-doubling ⇒ embeds in ℝ^{k(λ)}". The prose "doubling with constant at most λ" is also the standard textbook formulation.
- The constant 76800 = 300·16² is correctly absent. **Negligible; non-directional.**

**4. Bi-Lipschitz parametrisation `a·d ≤ d(f) ≤ D·a·d`, `1 ≤ D`**
- This matches the official file and the proof's normalisation ("lower constant 1, upper constant D"). It is also the standard "scaling × distortion" convention in metric embedding papers, Lang–Plaut included.
- It reveals nothing about direction, method or constants. **Negligible.**

**5. "k = 0 is allowed"**
- This could hint that the drafter considered edge cases in k, which mirrors the k > 0 restriction in the official theorem.
- But the solver never sees the official theorem. The remark reads as an ordinary precision note about `EuclideanSpace ℝ (Fin 0)`, and it affects neither direction. **Negligible.**

**6. Restriction to real ℓ₂, intrinsic doubling (open balls, centres in S)**
- These are standard, harmless conventions.
- Nothing points to the construction: no ℝ² ⊕ ⨁ ℝ^{N_j}, no strips or colours, no scales, no 1000^{−j}, no packing or Rademacher hint. **No leak.**

**7. Names and attribution**
- The namespace is `Problem`, not `OAI`. Declaration names (`RealL2`, `IsDoubling`, `AdmitsBiLipschitzEmbedding`, `P`) are descriptive and neutral.
- There is no paper title, date or solver identity, and nothing like "witness", "counterexample" or "construction". **No leak.**

## Verdict

VERDICT: not-leaky

## Edits

None are required. If you want to harden items 3–4 anyway, these optional cosmetic changes would make them fully generic:
- Inline the constant: `def IsDoubling (S) := ∃ bound : ℕ, ∀ x : S, ∀ r, 0 < r → ∃ centers : Finset S, …`, and drop `DoublingAtMost` from the conventions list.
- Use symmetric Lipschitz constants: `∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧ ∀ x y, L₁ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L₂ * dist x y`. Update the prose to match.

Neither edit changes the truth value of P.
