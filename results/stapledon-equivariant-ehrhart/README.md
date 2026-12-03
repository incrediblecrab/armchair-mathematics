# Equivariant Ehrhart theory: an effective φ[t] whose φ[1] is not a permutation representation

**Witness:** G = S₃ × C₅ = S₃ × ⟨z⟩ acting on the lattice polytope P = conv((Q, 0) ∪ (0, R)) ⊂ L_Q ⊕ L_R, of dimension 14 at height 1.
- **Q.** L_Q = ℤ³ ⊕ ℤ ⊕ ℤ with coordinates (x, w, h) and height h. Q = conv{(0, 1, 1), (−e_i, −1, 1), (u − e_i, −1, 1) : i = 1, 2, 3}, with u = (1, 1, 1). S₃ permutes x, and z acts trivially.
- **R.** L_R = {(a, b) ∈ ℤ⁵ ⊕ ℤ⁵ : Σa_i and Σb_i even}, with height (Σa_i + Σb_i)/2, and R = conv(2f₁, …, 2f₁₀). z rotates both five-coordinate blocks one step, and odd elements of S₃ exchange the blocks.

Its equivariant h*-series φ[t] is effective, but φ[1] takes the values 18, 12 and 6 at (g, z) for g the identity, a transposition and a 3-cycle. That makes the S₃-sign multiplicity (18 − 3·12 + 2·6)/6 = −1, so φ[1] is not a permutation representation.

**Prior work.** The Q block is Logan R. Chalmers's S₃ counterexample to Stapledon's Conjecture 12.1, printed with its full equivariant series by Oliver Clarke, [arXiv:2610.17988v1](https://arxiv.org/abs/2610.17988v1), §9, Example 9.1 (page 40). There φ_Q[t] is a polynomial that is not effective: its t² coefficient contains the sign representation with multiplicity −1. Conjecture 12.1 asserts, among other equivalences, that φ[t] is effective exactly when it is a polynomial, so this refutes it. Clarke's polytope is ours vertex for vertex, and his series gives our φ_Q row. What is new here is the join with the C₅-twisted simplex R, which makes φ[t] effective while φ[1](g, z) = φ_Q[1](g); that is the step from a counterexample to Conjecture 12.1 to one to Conjecture 12.2. **Caveat:** two Chalmers papers could not be read and might contain this step: Logan R. Chalmers, "Stapledon's effectiveness conjecture is false" (ResearchGate preprint, 2026, doi:10.13140/RG.2.2.10790.48962), and Aran S. Ziegler and Logan R. Chalmers, "Stapledon's Effectiveness Conjecture Holds in Dimension Three and Fails in Dimension Four" (preprints.org 202611.1588, November 16, 2026). Both returned HTTP 403; for the second only the abstract was read, through Crossref, and it does not mention Conjecture 12.2 or φ[1]. Whether the step is new is unconfirmed until they are read.

**In plain words:** Let a finite group act on a lattice polytope. Counting the lattice points of each dilate, element by element, gives a sequence of characters of the group, and these are packaged into one series of characters, the equivariant h*-series φ[t]. In 2010 Alan Stapledon conjectured that if every coefficient of φ[t] is the character of an honest representation, then their sum φ[1] is the character of the group permuting some finite set. He noted that this holds automatically for cyclic groups of prime order. It fails for the group S₃ × C₅ acting on a 14-dimensional polytope built as the join of two simple ones. Every coefficient of φ[t] is an honest representation, but no finite set can have φ[1] as its count of fixed points. Lean checks the whole argument, from Stapledon's definitions to the failure of the conjecture.

## The statement

**Alan Stapledon,** *Equivariant Ehrhart theory*, [arXiv:1003.5875v3](https://arxiv.org/abs/1003.5875v3). Read from the rendered pages:

- Page 11 (§4): "Let G be a finite group acting linearly on a lattice M′ = M ⊕ Z of rank d + 1 such that the projection M′ → Z is equivariant with respect to the trivial action of G on Z. Let P ⊆ M_R × 1 be a G-invariant, d-dimensional lattice polytope." G acts on M = M × 0 by ρ : G → GL(M). χ_mP is "the complex permutation representation induced by the action of G on the lattice points mP ∩ M".
- Page 2: the virtual characters φ_i are "determined by the equation Σ_{m≥0} χ_mP t^m = φ[t] / ((1 − t) det[I − ρt]) in R(G)[[t]], where φ[t] = φ[P, G; t] = Σ_i φ_i t^i". Page 10 notes that M′_ℂ ≅ M_ℂ ⊕ ℂ, so the denominator is det(I − t ρ′) for the action ρ′ on M′.
- Page 23: "We say that φ[t] is effective if all the virtual representations φ_i are effective representations."
- Page 36: "When φ[t] is effective, the ungraded character φ[1] = Σ_i φ_i has non-negative integer values (Proposition 6.4), and if G is cyclic of prime order, then this guarantees that φ[1] is a permutation representation."
- Page 37: "**Conjecture 12.2.** *If φ[t] is effective, then φ[1] is a permutation representation.*"

G is any finite group. A permutation representation is ℂ[X] for a finite G-set X, and its character is g ↦ #X^g. Characters determine representations, so the conclusion says that the class function φ[1] counts the fixed points of some finite G-set.

The conjecture is restated as open by Ardila, Supina and Vindas-Meléndez ([arXiv:1911.11159](https://arxiv.org/abs/1911.11159), Conjecture 5.6), by Clarke and Kölbl ([arXiv:2412.06524](https://arxiv.org/abs/2412.06524), Conjecture 1.3), and by Oliver Clarke ([arXiv:2610.17988v1](https://arxiv.org/abs/2610.17988v1), Remark 8.9, October 2026). The last of these is the citing paper.

## The counterexample

**The polytope satisfies the hypotheses.**
- S₃ × C₅ acts linearly on L_Q ⊕ L_R and preserves the height.
  - Exchanging the blocks commutes with rotating both blocks, and it preserves the two parity conditions.
  - The action of S₃ on L_R factors through the sign, so it is an action.
- Q and R are invariant, with lattice vertices: (0, 2f_i) has both block sums even.
- Q is 4-dimensional and R is 9-dimensional, so the join P has dimension 4 + 9 + 1 = 14. That equals rank(L_Q ⊕ L_R) − 1 = 15 − 1, as the setting requires.

**φ[t] factors.** The cone over P is the product of the cones over Q and R, and the lattice is the direct sum.
- So the fixed lattice points of (g, z^j) at height m are pairs of fixed points of total height m.
- The determinants multiply as well.
- Hence φ_P = φ_Q · φ_R as class functions, with φ_Q = (Σ_k #(kQ)^g t^k) · det(I − t ρ_{L_Q}(g)), and φ_R likewise.

**The two factors** (identity, transposition, 3-cycle):

| | identity | transposition | 3-cycle |
|---|---|---|---|
| φ_Q(g) | 1 + 4t + 8t² + 4t³ + t⁴ | 1 + 2t + 6t² + 2t³ + t⁴ | 1 + t + 2t² + t³ + t⁴ |
| φ_R(g, 1) | 1 + 20t + 110t² + 100t³ + 25t⁴ | 1 + 10t² + 5t⁴ | 1 + 20t + 110t² + 100t³ + 25t⁴ |
| φ_R(g, z^j), j ≠ 0 | 1 | 1 | 1 |

- Each fixed-point count is an Ehrhart quasi-polynomial of degree dim P^g, with period dividing the denominator D of the fixed polytope.
- So finitely many values determine the whole series: D(dim + 1) values suffice. That is at most 9 for Q and at most 10 for R.
- The gate computes 10 to 17 values for Q and 25 for R, and checks that every coefficient beyond t⁴ vanishes over that range.

**φ[t] is effective.** φ_P has degree 8. In every degree from 0 to 8, all 15 irreducible characters of S₃ × C₅ occur with nonnegative integer multiplicity.
- For each nontrivial character of C₅, the (trivial, sign, standard) multiplicities of S₃ are (0,0,0), (2,2,0), (16,14,4), (42,38,30), (77,64,68), (72,66,67), (45,37,30), (16,14,5), (3,2,0).
- For the trivial character of C₅ the first five are (1,0,0), (4,2,1), (21,13,6), (44,38,31), (78,64,68), and degrees 5 to 8 are as above.

**φ[1] is not a permutation representation.** φ[1] takes the values 4608, 192 and 1536 at (g, 1), and 18, 12 and 6 at (g, z^j) for j ≠ 0.
- Suppose φ[1] were the character of a finite G-set X.
- The order of g ∈ S₃ divides 6, which is prime to 5. So (g, z) fixes x exactly when (g, 1) and (1, z) both do, since (g, z)²⁵ = (g, 1) and (g, z)⁶ = (1, z).
- Hence g ↦ φ[1](g, z) = #(X^z)^g is the permutation character of S₃ on X^z, and its sign multiplicity is at least 0.
- It is (18 − 3·12 + 2·6)/6 = −1. That is a contradiction.

The positive values 4608, 192, 1536, 18, 12, 6 are consistent with Stapledon's Proposition 6.4. As his remark on page 36 predicts, the failure needs a group that is not cyclic of prime order. P does not have the integer decomposition property, which the conjecture does not assume.

## How it was checked

`src/final_check.py` uses only the Python standard library and runs within the 300-second sandbox on GitHub Actions. Its code is independent of the run's.

- **Q.** It finds the 6 facets of Q by exact linear algebra, and checks that Q is 4-dimensional and S₃-invariant. It counts the fixed lattice points of kQ for k up to 9, 13 and 16 (identity, transposition, 3-cycle) and multiplies by det(I − tρ). It gets the three rows above, with zeros through the computed range.
- **R.** It counts fixed lattice points by a dynamic programme over the cycles of each of the 30 group elements, tracking the two block parities, up to height 24. Multiplying by ∏(1 − t^length) gives the rows above, with zeros through t²⁴.
- **Effectiveness.** All 15 multiplicities are computed in exact cyclotomic arithmetic, ℤ[ω] with ω⁵ = 1. The gate first checks that the 15 characters are orthonormal.
- **φ[1].** It checks the values above and the sign multiplicity −1.
- **Controls and planted defects.**
  - The obstruction inequality holds, as a nonnegative multiple of 6, for the transitive G-sets G/H of all 12 subgroups H.
  - With C₅ acting trivially on R, φ[1](g, z) = φ[1](g, 1) and the obstruction no longer fires.
  - Q without its apex is not full-dimensional, and is rejected.

Gate output on GitHub Actions (December 2, 2026): 19 of 19 checks passed.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full.** It states Conjecture 12.2 from Stapledon's own definitions and proves it false with the witness above. Nothing in the chain from the polytope to the conclusion is left to computation outside Lean.

**The statement.** `StapledonEhrhart/Statement.lean` defines `Conjecture122 : Prop`.
- The lattice M′ is ℤ^ι for a finite type ι, and G is any finite group acting through a homomorphism ρ : G →* `Matrix ι ι ℤ`.
- `IsSetup ρ ℓ V` holds when:
  - the height v ↦ ℓ ⬝ v is G-invariant;
  - P = conv V (Mathlib's `convexHull` in ℝ^ι) has its finitely many lattice points V at height 1;
  - G permutes V;
  - V spans ℝ^ι, which says that P has dimension rank M.
- `ehrhartSeries ρ V g` is Σ_m #{lattice points of mP fixed by ρ(g)} t^m, with mP the dilate `(m : ℝ) • P`. That count is χ_mP(g), since the character of a permutation representation counts fixed points.
- `phi ρ V i g` is the t^i coefficient of that series times `Matrix.charpolyRev (ρ g)` = det(I − tρ(g)). This is Stapledon's relation Σ χ_mP t^m = φ[t] / ((1 − t) det[I − ρt]) solved for φ[t]. On M′ = M ⊕ ℤ the determinant det(I − tρ(g)) equals (1 − t) det(I − tρ_M(g)), because G acts trivially on M′/M (page 10: M′_ℂ ≅ M_ℂ ⊕ ℂ).
- Effective means every φ_i is the character of a finite-dimensional complex representation (`IsCharacter`).
- The conclusion is `IsPermutationCharacter`: the class function Σ_{i<N} φ_i counts the fixed points of some finite G-set. It is required for every N with φ_i = 0 for all i ≥ N. An effective φ[t] is a polynomial (page 23), and then this sum is φ[1]. Requiring it only for such N adds a hypothesis, so refuting the formal statement refutes Stapledon's.

**The proof.** `not_conjecture122 : ¬ Conjecture122` in `StapledonEhrhart/Main.lean`.
- *Coordinates* (`Witness.lean`). The R block uses the basis e_k + e_{k+1} of each even-sum lattice {a ∈ ℤ⁵ : Σa even}. In it z rotates coordinates, and the vertices 2f_k become the cyclic shifts of (1, −1, 1, −1, 1). So all of G acts on ℤ^15 by permuting coordinates. `isSetup` checks the hypotheses.
- *Lattice points of mP* (`Geometry.lean`, `mem_iff`). A lattice point lies in mP exactly when it satisfies the 16 facet inequalities of the cone over P and has height m. One direction is convexity. For the other, the point is written explicitly as a nonnegative combination of the 17 vertices.
- *Counting, for every m* (`Counting.lean`, `Series.lean`).
  - The fixed lattice points of the cone over Q are parametrised by (τ, n, r, j), and those over one block of R by a = β + 2y with β a 0/1 vector of even weight.
  - Each parameter set is split into translated copies of ℕ^k. That turns every Ehrhart series into a sum of terms X^s / ∏(1 − X^e).
  - P is the join of Q and R, so the series of P is the product of the two blocks' series (`ehrhart_of_params`).
- *Determinants* (`Determinants.lean`). det(I − tρ(g)) is computed by block decomposition. The 5-cycle uses an explicit LU factorisation.
- *φ[t]* (`phiSeries_rep`). At the 15 representatives (p, z^j), p ∈ {1, (0 1), (0 1 2)}, power-series algebra gives φ[t] = φ_Q · φ_R with the factors in the table above. φ is a class function for any setup (`ClassFunction.lean`), so `phi_eq` gives φ_i(g) for all 30 elements, and φ_i = 0 for i ≥ 9.
- *Effectiveness* (`Characters.lean`, `effective`). The trivial, sign and standard representations of S₃, and the trivial and reduced regular representations of C₅, are explicit integer matrix representations. Every φ_i equals Σ mult(i, a, b) · χ_a ⊠ χ_b with the nonnegative multiplicities listed above, checked by `decide +kernel` over the 30 elements.
- *Conclusion.* `phi_sum` shows that Σ_{i<9} φ_i is the class function `phi1` of `Obstruction.lean`. `not_isPermutationCharacter_phi1` shows that `phi1` is not a permutation character: for every finite G-set, the sign-weighted count of (p, z)-fixed points over p ∈ S₃ is at least 0, but here it is −6.

`StapledonEhrhart/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide`. Its output on GitHub Actions (December 3, 2026), compiling the modules as one file in the repository's Lean sandbox:

```
Stapledon122.fixed_iff depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.stab_sign_sum_nonneg depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.sign_sum_nonneg depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.sign_sum_nonneg_of_isPermutationCharacter depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.phi1_sign_sum depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.not_isPermutationCharacter_phi1 depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.isSetup depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.mem_iff depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.phi_conj depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.ehrhart_of_params depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.phiSeries_rep depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.phi_eq depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.effective depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.phi_sum depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.not_conjecture122 depends on: [propext, Classical.choice, Quot.sound]
```

Planted defects (December 3, 2026, same sandbox), each exit 1: with one coefficient of φ₃ at the identity changed from 704 to 705, the power-series identity, the decomposition into characters and the value of φ[1] all fail, and the audit reports `sorryAx` from the failed proof; a theorem proved by `sorry` fails the audit.

## What is not claimed

- Only Conjecture 12.2 is addressed. Conjecture 12.1 was already refuted by Chalmers's example, which is our Q (see the top); Conjectures 12.3 and 12.4 are not addressed here.
- No smaller group or polytope was searched for. For groups of order two, and for every cyclic group of prime order, the conjecture holds by Stapledon's remark.
- This is unrefereed, and has not been seen by Stapledon, Clarke or a specialist.

## Provenance

The witness was found by the frozen version-2 pipeline (run `targets/c0467-r1/` in `results/cited-open-conjectures/` on the `cited-open-conjectures` branch), then checked by hand.

The human input was a correction to the statement. The citing paper (Clarke, arXiv:2610.17988v1) works throughout with a group of order two ("From now on the group G = ⟨σ⟩ has order two", §2.2). In that setting Conjecture 12.2 holds automatically. A person wrote `targets/c0467/statement-corrected.md`, which restores Stapledon's standing hypothesis "Let G be a finite group …" from the original paper. Run c0467-r1 used that corrected statement and found the witness without further help.

## Prior work checked (December 2, 2026)

- **arXiv.** arXiv:1003.5875 is at version 3. An abstract search for "equivariant Ehrhart", newest first, found 11 papers. The newer full texts read were [2610.41529](https://arxiv.org/abs/2610.41529) (rational simplices; it mentions counterexamples to Conjecture 12.1, not 12.2), [2511.10373](https://arxiv.org/abs/2511.10373), [2409.01084](https://arxiv.org/abs/2409.01084) and [2312.14088](https://arxiv.org/abs/2312.14088). None of them settles Conjecture 12.2.
- **The papers that restate it.** All three (above) list Conjecture 12.2 as open. Other papers discuss Conjectures 12.1, 12.3 and 12.4 but not 12.2. These include Elia, Kim and Supina ([arXiv:2205.05900](https://arxiv.org/abs/2205.05900)), Santos and Stapledon ([arXiv:2311.17273](https://arxiv.org/abs/2311.17273)) and Clarke's Part I ([arXiv:2209.00755](https://arxiv.org/abs/2209.00755)).
- **Clarke's §9 (found by a literature audit on December 3, 2026).** The citing paper's own §9, "Other counterexamples" (pages 40–41), prints Chalmers's S₃ example (Example 9.1) and Ziegler's examples (Example 9.2). Both refute the Effectiveness Conjecture, Clarke's Conjecture 2.1, and so Conjecture 12.1; neither is about φ[1] or Conjecture 12.2. Example 9.1 is our Q. Credited at the top.
- **Chalmers's two papers.** Logan R. Chalmers, "Stapledon's effectiveness conjecture is false" (ResearchGate preprint, 2026, doi:10.13140/RG.2.2.10790.48962) and Aran S. Ziegler and Logan R. Chalmers, "Stapledon's Effectiveness Conjecture Holds in Dimension Three and Fails in Dimension Four" (preprints.org 202611.1588, November 16, 2026) could not be read (HTTP 403). The second one's abstract (Crossref) reports a four-dimensional reflexive counterexample with seven vertices and an S₃-action, formalised in Lean, and a proof that polynomiality implies effectiveness in dimension at most three. It does not mention Conjecture 12.2.
- **lefttosolve.** lefttosolve.com/p/arxiv-1003.5875 and /p/arxiv-2610.17988 return 404.
- **GitHub.** An issue search for the arXiv id finds only the-omega-institute/trureturing #26306 and #26354, which are Clarke's Conjectures 8.7 and 8.5. A code search for "equivariant Ehrhart" with "Conjecture 12.2" finds nothing.
- **From the hand check (not repeated here).** Nothing was found in mxym/math, Javiops/conjeturas-resultados, 1337isnot1337/solved-conjectures, s66lem/conjectures, kolinhuang0427/open-math-results or PrincipiaMathOrg. Linked-Liszt/formal-math-exploration covers only Clarke's questions. Zenodo and DataCite had nothing.

## Credit

Conjecture 12.2 and the setting are due to Alan Stapledon. The citation is due to Oliver Clarke. The Q block is Logan R. Chalmers's counterexample to Conjecture 12.1, as printed by Clarke in Example 9.1. The witness was found by an automated search, after a person corrected the statement, and checked by hand; not refereed. The Lean proof was drafted with GPT-6.2 Astra (OpenAI) and Claude Opus 5.5 (Anthropic).
