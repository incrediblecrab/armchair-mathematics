# Leak audit: Navier–Stokes on ℝ³ packet

## Findings

**1. The forced universal formulation (structural; moderate; cannot be fully removed)**
- *Where:* P quantifies over all admissible forces f ("…every admissible initial velocity u₀ and every admissible force f…"). It does not fix f ≡ 0.
- *What it reveals:* A solver who knows the Clay text will see that P is not Clay (A), which is unforced. P is exactly ¬(C). A neutral poser of "global regularity" would normally pose (A). Choosing the (C) dichotomy is what you would do if (C) had been proved. This points toward **not-P** (direction).
- *Method hint:* A free force is the well-known loophole: construct u, then define f as the momentum residual. That is rubric item N1.
- *Removability:* The official result does not settle unforced (A). The forced form is therefore intrinsic and can only be softened, not removed. Your notes already accept this.

**2. "Its negation, not-P, says the following: there are ν > 0, an admissible u₀ and an admissible f for which no global smooth solution exists." (moderate)**
- This is a near-verbatim paraphrase of Clay (C).
- Only the negative side gets its own prose spell-out. That asymmetry emphasizes not-P.
- It also tells the solver directly that the question is (C), which amplifies finding 1.
- The Lean file already states `¬ P`, so the sentence adds nothing a solver needs.

**3. "P is the global existence and smoothness assertion for the Navier–Stokes equations on ℝ³, with rapidly decaying data." (weak to moderate)**
- This invites comparison with Clay (A). On comparison the solver finds the force mismatch, which amplifies finding 1.
- It is also slightly inaccurate, since P is stronger than (A).
- The sentence is not needed.

**4. "In item 6 there is no factor 1/2, and the inequality is strict." (weak)**
- The displayed formula already says this.
- The remark draws attention to the energy bound, which is relevant to N5 and N6.
- The strict inequality with no ½ also fingerprints the Clay/Formal Conjectures source text.
- On direction or method alone it reveals little.

**5. Formal Conjectures fingerprint in FORMAL (weak)**
- Several field bodies are verbatim from FC `Millennium/NavierStokes.lean`:
  - `C / (1 + ‖x‖) ^ K` with `K : ℝ`
  - `nu • Δ (v · t) x - gradient (p · t) x + f x t`
  - `∃ E : ℝ, … < E`
- In `AdmissibleInit`, `div_free` comes before `smooth`. That is the FC order, and it is the reverse of the order in STATEMENT.
- A solver whose training data includes a post-September-2026 FC snapshot, where (C) is tagged `research solved`, could recognize the provenance. This is a weak hint toward who settled it and in which direction. It depends on training data, not on the packet's content.

**Checked and found neutral:**
- the ν-quantifier, which matches Clay;
- the `answer_P` / `answer_notP` ordering, with P first;
- the declaration names `divR`, `AdmissibleInit`, `AdmissibleForce`, `NSGlobalSol`, `square_integrable`, `bounded_energy`;
- the half-space smoothness, one-sided ∂ₜ, product-norm and totalization conventions, all of which are needed;
- "values at negative times play no role";
- that no Clay, Millennium or "open problem" framing appears, and no dates, names or institutions;
- that no pressure or derivative-decay caveat remains.

I found no hint of the construction, the constants (T* = 1, h, the scalings) or the comparison lemma.

VERDICT: minor

## Minimal edits

1. Delete both sentences in the Question section that begin "$P$ is the global existence and smoothness assertion…" and "Its negation, not-$P$, says…". Go straight from the definition of P to "Decide whether $P$ holds: prove $P$ or prove not-$P$."
2. Delete the sentence "In item 6 there is no factor $1/2$, and the inequality is strict."
3. In `formal.lean`, reorder the `AdmissibleInit` fields to `smooth`, `div_free`, `decay`, so they match STATEMENT and lose the FC field order. This is cosmetic; the field bodies stay the same.
4. Residual that cannot be removed: the universal quantifier over forces (finding 1). It is intrinsic to having the official theorem settle the question. Keep it documented as accepted in the notes. Edits 1–2 remove the prose that amplifies it.
