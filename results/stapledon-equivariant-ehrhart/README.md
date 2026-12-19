# Equivariant Ehrhart theory: φ[1] can fail to be a permutation representation, but every value of φ[1] is a non-negative integer

**Witness:** G = S₃ × C₅ = S₃ × ⟨z⟩ acting on the lattice polytope P = conv((Q, 0) ∪ (0, R)) ⊂ L_Q ⊕ L_R, of dimension 14 at height 1.
- **Q.** L_Q = ℤ³ ⊕ ℤ ⊕ ℤ with coordinates (x, w, h) and height h. Q = conv{(0, 1, 1), (−e_i, −1, 1), (u − e_i, −1, 1) : i = 1, 2, 3}, with u = (1, 1, 1). S₃ permutes x, and z acts trivially.
- **R.** L_R = {(a, b) ∈ ℤ⁵ ⊕ ℤ⁵ : Σa_i and Σb_i even}, with height (Σa_i + Σb_i)/2, and R = conv(2f₁, …, 2f₁₀). z rotates both five-coordinate blocks one step, and odd elements of S₃ exchange the blocks.

Its equivariant h*-series φ[t] is effective, but φ[1] takes the values 18, 12 and 6 at (g, z) for g the identity, a transposition and a 3-cycle. That makes the S₃-sign multiplicity (18 − 3·12 + 2·6)/6 = −1, so φ[1] is not a permutation representation.

**Second witness, for Conjecture 12.4 in its fixed-interior-point case:** G = C₂ = ⟨σ⟩ acting on the 17-dimensional free sum P = conv((E, 0) ∪ (0, Q)) ⊂ N ⊕ K, where E = [−1, 1]³ in N = {x ≡ y ≡ z mod 2} with σ negating x (Stapledon's Example 7.6), and Q is the simplex on the images of the basis vectors in K = ℤ¹⁵/ℤw, w = (6, 1¹⁴). The origin is a σ-fixed interior lattice point and φ[t] is a polynomial, but h*₁₀ = 14 while φ₁₀ = 14 · sign, so the trivial representation does not occur in φ₁₀. See [the section below](#conjecture-124-in-the-fixed-interior-point-case).

**Third witness, for Stapledon's fixed-interior-point case with every coefficient effective** (the hypothesis of Conjecture 1.5 of Clarke and Kölbl, who state Stapledon's Conjecture 12.4 in that form in order to refute it): the same free sum with Q the simplex on the images of the basis vectors in ℤ¹⁷/ℤq, q = (1⁹, 4³, 6³, 10, 13), of dimension 19. Now every coefficient of H*[t] = φ[t] is effective (a non-negative integer combination of the trivial and sign characters), but h*₁₀ = 44 while H*₁₀ = 44 · sign. See [the section below](#clarkekölbl-conjecture-15-in-the-fixed-interior-point-case).

**Conjecture 12.3 holds.** For every finite group acting on a lattice polytope as in Stapledon's setting and every g, the value φ\[1](g) at t = 1 of the rational function φ\[t](g) is a non-negative integer. Lean proves this from Stapledon's definitions, for every such polytope, by partitioning the cone of g-fixed points into simplicial cells and using a lattice-index identity found by GPT-6.2 Astra. That this value equals Stapledon's displayed formula dim(P_g)! vol(P_g) det(I − ρ(g))_{(M^g)^⊥} / ind(P_g) is his Proposition 6.4, which is proved in the paper and not formalized here. We found no prior proof of the general statement (see [the section below](#conjecture-123-every-value-of-φ1-is-a-non-negative-integer)).

**Prior work.** The Q block is Logan R. Chalmers's S₃ counterexample to Stapledon's Conjecture 12.1, printed with its full equivariant series by Oliver Clarke, [arXiv:2610.17988v1](https://arxiv.org/abs/2610.17988v1), §9, Example 9.1 (page 40). There φ_Q[t] is a polynomial that is not effective: its t² coefficient contains the sign representation with multiplicity −1. Conjecture 12.1 asserts, among other equivalences, that φ[t] is effective exactly when it is a polynomial, so this refutes it. Clarke's polytope is ours vertex for vertex, and his series gives our φ_Q row. What is new here is the join with the C₅-twisted simplex R, which makes φ[t] effective while φ[1](g, z) = φ_Q[1](g); that is the step from a counterexample to Conjecture 12.1 to one to Conjecture 12.2. The join is needed only for Stapledon's hypothesis. Clarke's series for Q sums to φ_Q[1] = 11χ₀ − χ₁ + 4χ₂ (trivial, sign and standard characters of S₃), so Q alone already has a polynomial φ[t] whose φ[1] is not a permutation representation, but that φ[t] is not effective. Clarke's Remark 8.9 (page 39) asks whether polynomiality of φ[t] implies that φ[1] is a permutation representation; the remark works in his setting of a group of order two, where a positive answer would follow from his Conjecture 8.5. Q is an S₃ example, so it says nothing about groups of order two; for finite groups in general it already answers that question negatively. That φ is multiplicative under joins is Stapledon's Lemma 2.22 (see below). Both of Chalmers's papers were read in full on December 3, 2026: "Stapledon's effectiveness conjecture is false" (ResearchGate preprint, 2026, doi:10.13140/RG.2.2.10790.48962; two pages: the S₃ example, a remark that dimension four is minimal among reflexive counterexamples, and a remark on the Santos–Stapledon example) and Ziegler and Chalmers, "Stapledon's Effectiveness Conjecture Holds in Dimension Three and Fails in Dimension Four" (preprints.org 202611.1588, 85 pages). Neither mentions Conjecture 12.2, 12.3 or 12.4, φ[1], joins or free sums; the join step is not in them. A third paper, by Chalmers and Ziegler (preprints.org 202612.0375, posted December 3, 2026), was found on December 4 and read in abstract only (see Prior work checked below).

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
- This is Stapledon's free-join formula, Lemma 2.22 of [arXiv:2311.17273v3](https://arxiv.org/abs/2311.17273v3) (page 15), which Clarke cites for Ziegler's examples (page 40). It is stated for G₁ × G₂ acting on the two factors separately; here G acts on both factors, which is its restriction to the diagonal copy of G in G × G.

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

**Where the conjecture holds.** Conjecture 12.2 is true in the smooth projective toric case. In Stapledon's Proposition 8.1 (page 25), P = {v ∈ M_ℝ : ψ(v) ≤ 1} for a smooth G-invariant fan △ with ψ the piecewise linear function that is 1 on its primitive ray vectors, and φ_i is the G-representation H^{2i}(X; ℂ) of the toric variety X = X(△); so φ[t] is effective and φ[1] is H*(X; ℂ) without its grading. Gui, Qin, Shen and Xiong ([arXiv:2609.06597](https://arxiv.org/abs/2609.06597), September 6, 2026, Theorem 1.2, page 2) prove that for a smooth polytopal fan and any finite group acting on it by lattice automorphisms, H*(X; ℂ) is a permutation representation after forgetting the grading. That answers, for smooth projective toric varieties, a question of Stanley that they cite as recorded by Stembridge (their Question 1.1); Browder ([arXiv:0810.5520](https://arxiv.org/abs/0810.5520), Theorem 1.1) had proved it for cyclic groups acting properly on a complete simplicial fan, and Stapledon notes Stembridge's Coxeter-fan case on page 36. Neither paper mentions Ehrhart theory or Stapledon; putting Theorem 1.2 together with Proposition 8.1 is our step. So whenever △ is complete and projective, Conjecture 12.2 holds for P. Our P is outside that case: Proposition 8.1 with a complete fan makes P reflexive, but a lattice point of the cone over P has height h_Q + h_R with both terms nonnegative integers, so every lattice point of P lies in Q or in R, and P has no interior lattice point.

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

The gate checks the Conjecture 12.2 witness only. The Conjecture 12.4 rows are recomputed by `src/recompute_124.py`, and the Conjecture 12.3 values on examples by `src/replay_123.py`; both are standalone scripts run on the repository's search runner, described in their sections.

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

## Conjecture 12.4 in the fixed-interior-point case

**The statement.** Stapledon, [arXiv:1003.5875v3](https://arxiv.org/abs/1003.5875v3), page 37, read on the rendered page:

> **Conjecture 12.4.** If φ[t] is a polynomial and h*_i > 0, then the trivial representation occurs with non-zero multiplicity in φ_i.
>
> It may also be interesting to consider the above conjecture in the special case when P contains a G-fixed lattice point in its interior (in this case, h_i > 0 for 0 ≤ i ≤ d).

The setting is that of §4 (above). h*(t) is φ[t] restricted to the trivial group (page 2), so h*_i = φ_i(1), and the multiplicity of the trivial representation in φ_i is (1/|G|) Σ_g φ_i(g).

Conjecture 12.4 itself was already false: Stapledon's later paper ([arXiv:2311.17273v3](https://arxiv.org/abs/2311.17273v3), Example 4.35) gives a 4-dimensional polytope with an involution and φ[t] = 1 + χt + t², and Clarke and Kölbl ([arXiv:2412.06524v2](https://arxiv.org/abs/2412.06524v2), Example 1.6) give the hypersimplices Δ_{2,n}. Further examples, not labelled as such by their authors, have φ₁ equal to the sign character while h*₁ = 1: Aran S. Ziegler's P₈ ([Zenodo 23202549](https://zenodo.org/records/23202549), October 7, 2026; d = 8, h* of degree 4) and Clarke's Examples 5.6 and 5.7 ([arXiv:2610.17988v1](https://arxiv.org/abs/2610.17988v1); d = 6, h* of degree 4 and 3). In all of these the degree of h* is below d, or the only lattice points are the vertices, so none has an interior lattice point. The special case is the part addressed here; no prior treatment of it was found (see Prior work below, with its caveat).

**The witness.** G = C₂ = ⟨σ⟩, and P = conv((E, 0) ∪ (0, Q)) ⊂ M = N ⊕ K, the free sum of two polytopes that both contain the origin in their interiors. P has dimension 3 + 14 = 17.
- E = [−1, 1]³ in N = {(x, y, z) ∈ ℤ³ : x ≡ y ≡ z mod 2}, and σ negates x. This is Stapledon's own Example 7.6 (pages 22–23, a reflexive 3-polytope with a G-fixed interior lattice point): there φ_E[t] = (1 + 3t + 8t² + 3t³ + t⁴)/(1 + t) + t(3 + 2t + 3t²)/(1 + t) · χ, which is not a polynomial.
- Q is the simplex on the images of the 15 basis vectors in K = ℤ¹⁵/ℤw, w = (6, 1¹⁴). σ acts trivially on K. Its h*-polynomial, from its 20 box points, is h*_Q = 1 + t + t² + 2t³ + t⁴ + 2t⁵ + t⁶ + 2t⁷ + t⁸ + t⁹ + 2t¹⁰ + t¹¹ + 2t¹² + t¹³ + t¹⁴, and h*_Q(−1) = 0.
- The origin is a σ-fixed lattice point in the interior of P.

By Stapledon's Proposition 6.12 (page 20: E is reflexive and Q contains the origin in its interior), φ_P = φ_E · φ_Q, and φ_Q = h*_Q because σ acts trivially on K. So φ[t](1) = (1 + 5t + 5t² + t³) · h*_Q and φ[t](σ) = (1 + 6t² + t⁴) · h*_Q/(1 + t). Both are polynomials of degree 17, because 1 + t divides h*_Q.

| i | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| h*_i = φ_i(1) | 1 | 6 | 11 | 13 | 17 | 18 | 18 | 18 | 18 | 17 | 14 | 17 | 18 | 18 | 17 | 12 | 6 | 1 |
| φ_i(σ) | 1 | 0 | 7 | 1 | 7 | 8 | 0 | 16 | −8 | 23 | −14 | 23 | −8 | 16 | −1 | 8 | 0 | 1 |
| trivial multiplicity | 1 | 3 | 9 | 7 | 12 | 13 | 9 | 17 | 5 | 20 | **0** | 20 | 5 | 17 | 8 | 10 | 3 | 1 |

In degree 10, h*₁₀ = 14 > 0 but φ₁₀(σ) = −14, so φ₁₀ is 14 copies of the sign character χ and the trivial representation occurs in it with multiplicity (14 − 14)/2 = 0. φ[t] is not effective (the sign multiplicity is −3 in degrees 9 and 11), which the conjecture allows: it assumes only that φ[t] is a polynomial.

**The two later restatements.** Stapledon's 2023 version ([arXiv:2311.17273v3](https://arxiv.org/abs/2311.17273v3), Conjecture 1.3, page 3) asks for the trivial representation in every coefficient that is "nonzero and effective". φ₁₀ = 14χ is nonzero and effective, so the witness is also a counterexample to that version, which his own Example 4.35 had already refuted; Lean proves that φ₁₀ is the character of a representation, but the 2023 version, whose setting allows affine actions, is not stated in Lean. The 2023 paper does not repeat the fixed-interior-point special case. What it carries forward is Question 4.36 (page 40): "Does Conjecture 1.3 hold if we further assume that P admits a G-invariant lattice triangulation?" This witness does not touch that question (see What is not claimed). Clarke and Kölbl ([arXiv:2412.06524v2](https://arxiv.org/abs/2412.06524v2), page 4) state the conjecture as their Conjecture 1.5, "([22, Conjecture 12.4])", assuming that the whole of H*[t] is an effective polynomial, and they state it in order to refute it. Our φ[t] is not effective, so this witness says nothing about that hypothesis; the third witness does (next section).

**Independent recomputation.** `src/recompute_124.py`, a standard-library script, run on the repository's search runner (December 3, 2026), recomputed both rows without the box formula. It counts the lattice points of kQ for k ≤ 60 by stars and bars over the facet description (agreeing with the box formula), checks the cube counts (m + 1)³ + m³ and (2⌊m/2⌋ + 1)² by brute force for m ≤ 12, and then counts the fixed lattice points of mP by convolving the cube's gauge shells with the counts of kQ, which is the free-sum formula, not an independent count in dimension 17. That formula was checked against brute-force enumeration, with facets found by exhaustive search over vertex subsets, only on the 5-dimensional analogue w = (2, 1, 1) for m ≤ 3. φ[t] computed this way as a power series to degree 60 matches the table, and its coefficients vanish from degree 18 on. The same script reproduces the run's original 34-dimensional witness (below), with φ₁₃ = 17χ. The Lean proof does not rely on any of this: it proves the free-sum count itself.

**Lean.** Same package, same definitions as Conjecture 12.2 (`phi`, `IsSetup`, `polytope`).
- *The statement* (`StapledonEhrhart/Statement124.lean`). `Conjecture124` is the conjecture as printed: for every setup with φ[t] a polynomial (`PhiIsPolynomial`: φ_i(g) = 0 for all g once i is large), every i with φ_i(1) > 0 has `trivialMult` = (Σ_g φ_i(g))/|G| ≠ 0. `Conjecture124Fixed` adds `HasFixedInteriorPoint`: a lattice point v₀ with ρ(g)v₀ = v₀ for all g that lies in Mathlib's `intrinsicInterior ℝ P`, the interior of P relative to its affine span, which is M_ℝ × 1. The hypothesis h*_i > 0 is kept as printed, which only weakens the formal conjecture.
- *The proof* (`FreeSum.lean`, `FreeSumCount.lean`, `Main124.lean`), for Q = conv(e₁, …, eₙ, −w) ⊂ ℤⁿ with any positive weights w and n = 14, w = (6, 1¹³) at the end. This is the same simplex as K = ℤ¹⁵/ℤw with w = (6, 1¹⁴) above: eliminating the coordinate whose weight is 1 identifies K with ℤ¹⁴, and its basis image becomes −w′ with w′ = (6, 1¹³).
  - `isSetup`: the hypotheses of §4; the vertices span ℝ¹⁸.
  - `mem_iff`: a lattice point (u, v, h) lies in mP exactly when h = m and (v, m − ‖x(u)‖_∞) lies in the cone over Q. One direction is convexity of the 6 · 15 facet inequalities; the other writes the point with explicit nonnegative weights on the 23 vertices.
  - `z0_interior`: the origin (0, 0, 1) is σ-fixed and lies in `intrinsicInterior ℝ P`, via an explicit ball inside P within its affine span.
  - `ehrhart_one`, `ehrhart_σ`: for every m, the fixed lattice points of mP are parametrised by (fixed u) × (k, a, n) ∈ Fin W × ℕ × ℕⁿ, with v_j = n_j − w_j a − ⌊w_j k/W⌋ (`vOf`). The cube counts come from explicit bijections with boxes (`card_cube`, `card_sq`).
  - `phi_one`, `phi_σ`: φ[t](1) = (1 + 5t + 5t² + t³) · h*_Q and (1 + t) · φ[t](σ) = (1 + 6t² + t⁴) · h*_Q, with det(I − tρ(g)) computed by blocks. `HQ_wW` evaluates h*_Q = (1 + t) · B(t) by `decide +kernel` on the 20 box heights, and `phi_eq` reads off the table above.
  - `trivialMult_ten`, `phi_ten_isCharacter`: ⟨φ₁₀, 1⟩ = 0, and φ₁₀ is the character of 14 copies of the sign representation.
  - `not_conjecture124Fixed : ¬ Conjecture124Fixed`, and `not_conjecture124 : ¬ Conjecture124` as a corollary (that part was already known).
- Proposition 6.12 is not used: the factorisation is proved for this P directly. No proof uses `native_decide`.

Audit output on GitHub Actions (December 3, 2026), compiling all modules of the package (old and new) concatenated as one file in the repository's Lean sandbox, with the module doc comments removed to fit the sandbox's size limit. The package's own `lake build` in `lean.yml` has since passed on this branch (run 47192687482, December 3, 2026); the sandbox output was:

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
Stapledon124.isSetup depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.mem_iff depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.z0_interior depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.ehrhart_one depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.ehrhart_σ depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.cube_series depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.sq_series depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.phi_one depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.phi_σ depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.HQ_wW depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.phi_eq depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.trivialMult_ten depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.phi_ten_isCharacter depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.not_conjecture124Fixed depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.not_conjecture124 depends on: [propext, Classical.choice, Quot.sound]
```

Planted defect (December 3, 2026, same sandbox): with φ₁₀(σ) changed from −14 to −13 in the table, `phiSeries_σ` and `phi_ten_σ` fail to compile, `not_conjecture124Fixed` depends on `sorryAx`, and the run exits 1.

**Provenance.** The target is follow-up `f011` of the cited-open-conjectures experiment (`results/cited-open-conjectures/` on the `cited-open-conjectures` branch). It was chosen by a person from the open statements this folder's source leaves, and its statement (`targets/f011/statement-corrected.md`) was written by a person from the rendered page, pointing the run at the special case because Conjecture 12.4 itself was already refuted. Run `targets/f011-r1/` found the free sum of the parity cube with the simplex for w = (1³⁰, 2, 8), of dimension 34, where φ₁₃ = 17χ. The hand check (`hand-checks.md`, E8) confirmed it and, searching the same construction over all weight vectors with Σw ≤ 40, found the smallest dimension 17, with w = (6, 1¹⁴). That smaller instance is the one formalised here; it has the same shape as the run's. That E is Stapledon's Example 7.6, and that φ_P = φ_E · h*_Q is his Proposition 6.12, was noticed while formalising.

**Prior work.** No paper we found addresses the fixed-interior-point special case. The known counterexamples to Conjecture 12.4 (above) have no interior lattice point. Elia, Kim and Supina ([arXiv:2205.05900](https://arxiv.org/abs/2205.05900)) note an example that supports it. Clarke, Higashitani and Kölbl ([arXiv:2209.00755](https://arxiv.org/abs/2209.00755)), Clarke ([arXiv:2610.17988v1](https://arxiv.org/abs/2610.17988v1)), [arXiv:2610.41529](https://arxiv.org/abs/2610.41529), [arXiv:2511.10373](https://arxiv.org/abs/2511.10373) and [arXiv:2312.14088](https://arxiv.org/abs/2312.14088) do not discuss the special case. Neither do the other papers citing arXiv:1003.5875 since 2024 (Semantic Scholar's citation list, checked December 3, 2026: arXiv:2606.11005, 2605.15061, 2605.05695, 2511.16612, 2508.10236, 2505.07623, 2504.19008 and 2501.00108, searched in full text). A web search on December 3, 2026 for the conjecture with "fixed interior lattice point" found only papers listed here. GitHub code searches for "Stapledon" and "1003.5875" in Javiops/conjeturas-resultados, mxym/math, 1337isnot1337/solved-conjectures, the-omega-institute/trureturing and lefttosolve2/open-math-agents found nothing, which only says nothing is indexed there. A second audit the same day read the full texts of all 39 arXiv papers citing arXiv:1003.5875 from 2011 to 2026 (OpenAlex and Semantic Scholar lists, with zbMATH's five), grepping for 12.4, "Conjecture 12", interior, trivial representation and fixed point and reading every hit in context; it also searched MathOverflow and Mathematics Stack Exchange (nothing relevant) and read Supina's thesis (which checks 12.4 for permutahedra only). None treats the special case. **The mechanism is not ours.** Ziegler's note (above) joins a reflected square with a simplex Q whose h*_Q(−1) = 0, which cancels the pole at t = −1 and leaves a polynomial φ[t] that is not effective; Clarke prints these as Example 9.2. Our witness uses the same cancellation, with Stapledon's cube (Example 7.6) in place of the square and his free-sum formula (Proposition 6.12) in place of the join. Neither Ziegler nor Clarke mentions Conjecture 12.4 or an interior fixed point; what is new here is applying the mechanism to that special case, which a specialist may regard as a short step (see What is not claimed). **Chalmers's papers** (read in full on December 3, 2026; see the top) concern a reflexive 4-dimensional polytope with an S₃-action, which has a G-fixed interior lattice point. It is Clarke's Example 9.1, our Q, and its trivial multiplicities are 1, 2, 5, 2, 1, all nonzero, so it supports the special case. Ziegler and Chalmers's Theorem 3.2 (a G-fixed lattice point gives an effective φ[t]) is stated for dimension 3 only; our witness has dimension 17. Neither paper treats Conjecture 12.4. **Kölbl's thesis** (Osaka, 2025; see Prior work checked below) has examples with a G-fixed interior lattice point, the symmetric edge polytopes of cycles, and in them the trivial representation occurs in every coefficient; they support the special case.

## Clarke–Kölbl Conjecture 1.5 in the fixed-interior-point case

**The statement.** Oliver Clarke and Max Kölbl, [arXiv:2412.06524v2](https://arxiv.org/abs/2412.06524v2), page 4, read on the rendered page:

> **Conjecture 1.5** ([22, Conjecture 12.4]). Let P be a G-invariant polytope. Assume H*(P; G)[t] is an effective polynomial. If the coefficient of t^m in h*_P(t) is positive, then the coefficient of t^m in H*(P; G)[t] contains the trivial representation with non-zero multiplicity.

- Their H*(P; G) is Stapledon's φ[t] (page 6: EES_P[t] = Σ_m χ_m t^m = H*(P; G)[t] / det(I_{n+1} − tρ)), and it is the equivariant H*-polynomial when its coefficients are eventually zero (page 7).
- Definition 2.5 (page 7): "An element of R(G) is effective if it is a representation, or in other words, it can be expressed as a non-negative integer sum of irreducible representations. We say that the H*-series H* = Σ_{m≥0} H*_m t^m is effective if H*_m is a effective for each m ≥ 0."
- The setup (page 5): G ≤ GL_{n+1}(ℤ) finite, a primitive lattice vector a spanning a G-fixed line A, and P in the affine hyperplane (k/d)a + A^⊥ at height k, where d is the index of (A^⊥ ∩ ℤ^{n+1}) + ℤa.

The difference from Stapledon's Conjecture 12.4 is the hypothesis that the whole of H* is effective, not only a polynomial. The 17-dimensional witness above has a non-effective φ[t], so it does not apply.

**Clarke and Kölbl state Conjecture 1.5 in order to refute it.** The sentence that introduces it ends "which provides a family of counter examples to the following conjecture": their Example 1.6, the hypersimplex Δ_{2,n} under Sₙ, n ≥ 4. The paragraph after it reads: "Stapledon has already given a counterexample to Conjecture 1.5 [24, Example 4.35] and asked whether the conjecture holds if we further assume that P exhibits a G-invariant lattice triangulation." Here [24] is [arXiv:2311.17273v3](https://arxiv.org/abs/2311.17273v3). Both examples have an effective H*-polynomial with no trivial representation in H*₁, and neither has an interior lattice point. Clarke and Kölbl do not mention a G-fixed interior lattice point, and the open question they carry forward (page 4, and again on page 26) is the invariant-triangulation one, Stapledon's Question 4.36, which this witness does not touch (see What is not claimed).

**What this section answers** is Stapledon's 2010 special case (arXiv:1003.5875v3, page 37: "the special case when P contains a G-fixed lattice point in its interior"), under the extra hypothesis, taken from Conjecture 1.5, that H*[t] is effective. Stapledon suggested that special case for Conjecture 12.4 itself and did not repeat it in his 2023 restatement. Adding the effectiveness hypothesis to it is our restriction: no paper we found poses the two together.

**The witness.** The construction of the previous section with other weights. G = C₂ = ⟨σ⟩ and P = E ⊕ Q, where E = [−1, 1]³ lies in N = {x ≡ y ≡ z mod 2} with σ negating x, and Q is the simplex on the images of the 17 basis vectors in K = ℤ¹⁷/ℤq, q = (1⁹, 4³, 6³, 10, 13), with Σq = 62. σ acts trivially on K. P has dimension 3 + 16 = 19, and the origin is a σ-fixed interior lattice point.
- From its 62 box points, h*_Q = 1 + t + t² + t³ + 2t⁴ + 6t⁵ + 6t⁶ + 12t⁷ + 2t⁸ + 2t⁹ + 12t¹⁰ + 6t¹¹ + 5t¹² + 2t¹³ + t¹⁴ + t¹⁵ + t¹⁶, and h*_Q(−1) = 0.
- H*[t](1) = (1 + 5t + 5t² + t³) · h*_Q and H*[t](σ) = (1 + 6t² + t⁴) · h*_Q/(1 + t), both polynomials of degree 19.

| m | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| h*_m = H*_m(1) | 1 | 6 | 11 | 12 | 13 | 22 | 47 | 74 | 98 | 78 | 44 | 78 | 97 | 69 | 42 | 21 | 13 | 11 | 6 | 1 |
| H*_m(σ) | 1 | 0 | 7 | 0 | 9 | 4 | 15 | 34 | 6 | 74 | −44 | 74 | 5 | 35 | 8 | 11 | 1 | 7 | 0 | 1 |
| trivial multiplicity | 1 | 3 | 9 | 6 | 11 | 13 | 31 | 54 | 52 | 76 | **0** | 76 | 51 | 52 | 25 | 16 | 7 | 9 | 3 | 1 |
| sign multiplicity | 0 | 3 | 2 | 6 | 2 | 9 | 16 | 20 | 46 | 2 | 44 | 2 | 46 | 17 | 17 | 5 | 6 | 2 | 3 | 0 |

Every multiplicity is a non-negative integer and H*_m = 0 for m ≥ 20, so H* is an effective polynomial. In degree 10, h*₁₀ = 44 > 0 but H*₁₀ = 44 · sign, so the trivial representation does not occur in it.

The witness is also a literal instance of Clarke and Kölbl's setup. σ acts faithfully and fixes the height vector a = (0, …, 0, 1), which is primitive with a · a = 1, so d = 1, A^⊥ is the hyperplane of height 0, and P lies at height k = 1.

**Lean.** Same package, same definitions (`phi`, `IsSetup`, `PhiIsPolynomial`, `HasFixedInteriorPoint`, `trivialMult`).
- *The statement* (`StapledonEhrhart/Statement15.lean`).
  - `PhiIsEffective`: every H*_m is `IsCharacter`, the character of a finite-dimensional complex representation. This is the notion of effective already used for Conjecture 12.2. A virtual character is a non-negative integer sum of irreducible characters exactly when it is the character of a representation (the zero representation for 0), so this is Definition 2.5. For C₂ it says that both (H*_m(1) ± H*_m(σ))/2 are non-negative integers.
  - `Conjecture15Fixed` takes Stapledon's setting (`IsSetup`) and adds two hypotheses from Clarke and Kölbl's setup: ρ is injective (G ≤ GL_{n+1}(ℤ)), and the height vector ℓ is fixed by every ρ(g). Then a = ℓ is primitive, A^⊥ = ker ℓ, d = a · a, and the hyperplane ℓ = 1 is their (k/d)a + A^⊥ with k = 1. It then assumes `HasFixedInteriorPoint`, `PhiIsPolynomial` and `PhiIsEffective`, and concludes `trivialMult ≠ 0` whenever H*_m(1) > 0.
  - Clarke and Kölbl allow any polytope at any height k. Restricting to full-dimensional lattice polytopes at height 1 only adds hypotheses, so the formal statement is weaker than theirs, and refuting it refutes Conjecture 1.5 in this case.
  - `Conjecture15` is the printed statement in the same setting. `Conjecture124Fixed.to15` shows that Stapledon's special case implies this one, so the new refutation is the stronger result.
- *The proof* (`StapledonEhrhart/Main15.lean`). `FreeSum.lean` and `FreeSumCount.lean` hold for any positive weights, so `isSetup`, `mem_iff`, `z0_interior`, `phi_one` and `phi_σ` apply unchanged with n = 16 and w = (1⁸, 4³, 6³, 10, 13) (q with one weight 1 eliminated). Only the tables are new.
  - `HQ_wF`: the 62 box heights by `decide +kernel`, and h*_Q = (1 + t) · B(t).
  - `phi_eq`: the table above, with H*_m = 0 for m ≥ 20.
  - `effective`: H*_m is the character of trivial-multiplicity copies of the trivial representation plus sign-multiplicity copies of the sign. The representation is ℂ^a × ℂ^b with σ acting as (1, −1) (`isCharacter_C2`), the zero representation for m ≥ 20.
  - `trivialMult_ten`: ⟨H*₁₀, 1⟩ = (44 − 44)/2 = 0.
  - `ρW_injective`, `ℓW_fixed`: the hypotheses taken from Clarke and Kölbl's setup.
  - `not_conjecture15Fixed : ¬ Conjecture15Fixed`, and `not_conjecture15 : ¬ Conjecture15` as a corollary (that part was already known).
- No proof uses `native_decide`.

Audit output on GitHub Actions (December 4, 2026), compiling the modules this result depends on (`Obstruction`, `Statement`, `Witness`, `Geometry`, `Counting`, `Determinants`, `Statement124`, `FreeSum`, `FreeSumCount`, `Main124`, `Statement15`, `Main15`) concatenated as one file in the repository's Lean sandbox (Lean and Mathlib v4.36.0), with the `#assert_standard_axioms` lines added to `Audit.lean`. The package's own `lake build` in `lean.yml` has since passed on this change (run 47280170446 on the branch and run 47282874231 on main, December 4, 2026). The sandbox output was:

```
Stapledon124.not_conjecture124Fixed depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.not_conjecture124 depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.HQ_wF depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.phi_eq depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.isCharacter_C2 depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.effective depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.trivialMult_ten depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.ρW_injective depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.ℓW_fixed depends on: [propext, Classical.choice, Quot.sound]
Stapledon124.Conjecture124Fixed.to15 depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.not_conjecture15Fixed depends on: [propext, Classical.choice, Quot.sound]
Stapledon15.not_conjecture15 depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

Planted defects (December 4, 2026, same sandbox), each exit 1. With `trivialMult_ten` proved by `sorry`, the audit rejects it and the two refutations for `sorryAx`. With `tabF_split` proved by `native_decide`, the audit rejects `effective` and both refutations for the native-evaluation axiom. With h*₁₀ changed from 44 to 45 in the table (and the trivial multiplicity from 0 to 1 to match), `phiSeries_one`, `tabF_split` and `hstar_ten` fail to compile. With the degree-9 multiplicities changed from (76, 2) to (75, 3), which keeps h*₉ = 78 but gives H*₉(σ) = 72 instead of 74, `tabF_split` fails and the audit rejects `effective`.

**Provenance.** The target is follow-up `f013` of the cited-open-conjectures experiment (`results/cited-open-conjectures/`). A person wrote its statement (`targets/f013/statement-corrected.md`) from the rendered pages, restricting Conjecture 1.5 to Stapledon's special case because the printed conjecture was already refuted. Run `targets/f013-r1/` (GPT-6.2 Astra) found the 19-dimensional witness above. Hand check E13 (`hand-checks.md`) confirmed it on the rendered pages and recomputed it on the repository's search runner. It counted h*_Q two ways (box points, and lattice points of kQ by minimal representatives) and checked the cube counts by brute force. It checked the free-sum count by brute force on a small analogue for m ≤ 3, and found every multiplicity in the table non-negative, with H* vanishing from degree 20 to 99. The Lean proof does not rely on that computation: it proves the count itself.

**Prior work.** No paper we found treats the fixed-interior-point case with H*[t] effective. What the hand check found (E13):
- **The mechanism is Ziegler's.** In Ziegler's note ([Zenodo 23202549](https://zenodo.org/records/23202549)), printed by Clarke as Example 9.2 of [arXiv:2610.17988v1](https://arxiv.org/abs/2610.17988v1), h*_Q(−1) = 0 cancels the pole at t = −1. Here that device is applied to a free sum with the cube instead of a join with a square. Ziegler's free joins R(Q) themselves cannot refute Conjecture 1.5. There φ = (1 + t + t²)q · χ₀ + tq · χ₁ with q = h*_Q/(1 + t), and when φ is effective (q ≥ 0) the trivial part vanishes only where h*_m = 0.
- **Clarke's §9** (arXiv:2610.17988v1, pages 40–41) records Chalmers's S₃ example (Example 9.1) and Ziegler's examples (Example 9.2) as counterexamples to the Effectiveness Conjecture 12.1. Chalmers's example is reflexive, so it has an interior fixed point, but its φ is not effective. Clarke's §5 repeats Stapledon's Example 4.35, which has no interior lattice point, as the counterexample to Conjecture 12.4.
- **Kölbl's thesis, Chapter 6** (Osaka, 2025; Clarke, Higashitani and Kölbl, [arXiv:2209.00755](https://arxiv.org/abs/2209.00755)) has interior-point families, the symmetric edge polytopes of cycles. There the trivial multiplicity is (h_j + g_j)/2 with g_j ≥ 0 under S₂ (Theorem 3.6 of arXiv:2209.00755), and positive for the dihedral groups, so they support the special case.
- **Chalmers's two earlier papers** were read in full on December 3, 2026 (see the top). Neither treats Conjecture 12.4 or 1.5. The abstract of the third (Chalmers and Ziegler, preprints.org 202612.0375; see Prior work checked) concerns only the effectiveness conjecture. Ziegler and Chalmers's Theorem 3.2, on a G-fixed lattice point, is for dimension 3 only.
- Elia, Kim and Supina and the Uchiumi papers do not address Conjecture 12.4 in this case. A Zenodo search found only the Ziegler and Chalmers records, and a DataCite search for Stapledon found nothing further. GitHub issue searches and the AI-result repositories listed below turned up nothing, and lefttosolve returns 404 for arXiv:2412.06524.

## Conjecture 12.3: every value of φ[1] is a non-negative integer

**The statement.** Stapledon, [arXiv:1003.5875v3](https://arxiv.org/abs/1003.5875v3), page 37, read on the rendered page:

> If φ[t] is not a polynomial, then one can still define a rational character φ[1] (Lemma 6.3). We conjecture that φ[1] in fact takes (non-negative) integer values (cf. Proposition 6.4).
>
> **Conjecture 12.3.** For any g in G, φ\[1](g) = dim(P_g)! vol(P_g) det(I − ρ(g))_{(M^g)^⊥} / ind(P_g) is a non-negative integer.

The setting and φ[t] are those of §4 and §6 (above). Lemma 6.3 (page 16): "For any g in G, φ\[t](g) is a rational function in t that is regular at t = 1." φ\[1](g) is the value of that rational function at t = 1; the power series φ\[t](g) need not converge there. The displayed equality is Stapledon's Proposition 6.4 (page 17), which he proves, so what is conjectured is that this value is a non-negative integer. His Remark 6.5 (page 17) notes that this holds when φ[t] is a polynomial, so the open part is the case in which φ[t] is not a polynomial. Character theory does not give it: for the unit square with ℤ/4 rotating it about its centre, φ[1] takes the values 2, 1, 2, 1 on the identity, the quarter turn, the half turn and the three-quarter turn, so ⟨φ[1], 1⟩ = 6/4 is not an integer and φ[1] is not a virtual character, while each value is an integer.

**What Lean proves.** [Lean] `Stapledon123.conjecture123 : Conjecture123`, in `StapledonEhrhart/Main123.lean`. The statement is in `StapledonEhrhart/Statement123.lean` and uses the definitions of Conjecture 12.2 (`IsSetup`, `ehrhartSeries`, `phiSeries`, imported from `Statement.lean`, not redefined).
- `HasValueAt1 φ c` holds when there are integer polynomials p and q with q(1) ≠ 0, φ · q = p in ℤ[[t]], and p(1) = c · q(1). Then φ is the rational function p/q, which is regular at 1 with value c. `HasValueAt1.unique` proves that c does not depend on the choice of p and q.
- `Conjecture123`: for every finite group G, every ρ : G →* `Matrix ι ι ℤ`, height ℓ and finite set V with `IsSetup ρ ℓ V`, and every g ∈ G, there is a natural number n with `HasValueAt1 (phiSeries ρ V g) n`.
- The conclusion also asserts that p and q exist, which is Lemma 6.3, so the formal statement is at least as strong as the conjecture's content.
- To read the statement one needs only `IsSetup`, `phiSeries`, `ehrhartSeries`, `fixedLatticePoints`, `polytope`, `toReal`, Mathlib's `Matrix.charpolyRev` and `HasValueAt1`. The definitions in `Defs123.lean` are used by the proof only.

**What Lean does not prove.**
- (a) [written] The displayed formula. Lean proves that φ\[1](g) is a natural number. That φ\[1](g) equals dim(P_g)! vol(P_g) det(I − ρ(g))_{(M^g)^⊥} / ind(P_g) is Stapledon's Proposition 6.4, proved in the paper and not formalized here. So the integrality of the displayed expression follows from the Lean theorem together with the paper's proof of Proposition 6.4, not from Lean alone. The link is sketched below.
- (b) A degenerate instance. The formal statement also admits an empty ι with V = ∅, which lies outside the paper (there d = −1). In that instance φ[t] = 0 and the conclusion holds with n = 0. It adds a trivially true case and excludes none of the paper's.
- (c) [written] The determinant on M′ in place of M. `phiSeries` multiplies the Ehrhart series by det(I − tρ(g)) on M′ = ℤ^ι (Mathlib's `charpolyRev`), whereas Stapledon divides by (1 − t) det(I − tρ_M(g)) on M. They agree: in a basis of M′ made of a basis of M = ker ℓ and one vector e₀ of height 1, ρ(g)e₀ − e₀ has height 0, so the matrix of ρ(g) is block upper triangular with diagonal blocks ρ_M(g) and 1. This is the same encoding as for Conjecture 12.2, and the identity is not proved in Lean.
- (d) [written] Positivity and the explicit value. The proof shows φ\[1](g) = [K : (1 − g)N] · Σ_S [TN : Λ_S] (notation below), which is at least 1. Lean builds this number inside the proof of `conjecture123` but exports only that a natural number exists, so the formula, its divisibility by [K : (1 − g)N] and the bound φ\[1](g) ≥ 1 are written proof checked by the replay below, not Lean.

**The proof.** Fix g of order r, let A be its matrix on N = M′ = ℤ^n, and put T = I + A + ⋯ + A^(r−1), F = {x ∈ N : Ax = x} of rank e, K = N ∩ ker T, and w_v = Tv for v ∈ V. Then AT = TA = T, T is r times the identity on F, F ∩ K = 0, (1 − A)N ⊆ K, and ℓ(Tx) = rℓ(x). Every step below is a theorem of the Lean proof, named in brackets; the argument does not use volumes, triangulations or Ehrhart quasi-polynomials.
1. *The fixed points form a cone* (`fixedLatticePoints_eq_coneSlice`, `Geometry123.lean`). The g-fixed lattice points of mP are exactly the lattice points at height m of the cone C generated by the w_v. If x = Σλ_v v ∈ mP is fixed, then rx = Tx = Σλ_v w_v. Conversely, Σc_v w_v = Σ_v Σ_{j<r} c_v A^j v is a non-negative combination of points of V with total weight equal to its height, and it is fixed because AT = T.
2. *A partition of the cone into open simplicial cells* (`cone_partition`, `Partition123.lean`). Every y ∈ C has a unique lexicographically smallest non-negative representation y = Σc_i w_i, and its support S(y) is linearly independent. The open cones on the supports that occur partition C. The key step: if c represents y and d is a relation Σd_i w_i = 0 whose first non-zero entry is negative and which is non-negative wherever c vanishes, then c + εd is a smaller representation for small ε > 0.
3. *Counting cell by cell* (`coneSeries_mul`, `card_le_finrank`, `boxSet_ncard`; `ConeSeries123.lean`, `Box123.lean`). For an independent S, every lattice point of the open cell is a point of the half-open box {Σ_{i∈S} c_i w_i : 0 < c_i ≤ 1} plus a non-negative integer combination of the w_i, uniquely, and each w_i has height r. Hence (Σ_m χ_mP(g) t^m)(1 − t^r)^e = R(t) is a polynomial, and R(1) is the number of box points of the cells with |S| = e. Such a box has [F : Λ_S] lattice points, where Λ_S is the lattice generated by the w_i, i ∈ S.
4. *The determinant* (`charpolyRev_factor`, `Charpoly123.lean`). det(I − tA) = (1 − t)^e Q(t) with Q(1) = det((1 − A)|_K) > 0. For 0 ≤ t < 1, (I − tA_K) Σ_{j<r} t^j A_K^j = (1 − t^r)I, so Q(t) ≠ 0. At t = 1, 1 − A is injective on K because F ∩ K = 0. As Q(0) = 1, the intermediate value theorem gives Q(1) > 0.
5. *The index chain* (`detMov_natAbs`, `index_identity`, `Index123.lean`). Q(1) = [K : (1 − A)N] · [TN : rF], and [F : Λ] · [TN : rF] = r^e · [TN : Λ] for every Λ ⊆ TN of finite index. This is the lattice-index argument of GPT-6.2 Astra's run f010-r1.
6. *Assembly* (`conjecture123`, `Main123.lean`). With q(t) = (1 + t + ⋯ + t^(r−1))^e, so that (1 − t)^e q = (1 − t^r)^e and q(1) = r^e, one has φ\[t](g) · q = R · Q. So φ\[t](g) has a value at 1, namely R(1)Q(1)/r^e = [K : (1 − A)N] · Σ_{S, |S| = e} [TN : Λ_S], a natural number.

[written] The value is at least 1: the w_v span F ⊗ ℝ, so some cell has |S| = e, and every index in the formula is at least 1. [written] The link to the displayed formula (caveat (a)) follows Stapledon's printed proof of Proposition 6.4. P_g = C ∩ {ℓ = 1} has dimension e − 1, and by his Lemma 5.2 χ_mP(g) counts the lattice points of mP_g. The leading coefficient of that count is vol(P_g) when ind(P_g) divides m and 0 otherwise, with vol relative to the lattice of integer vectors parallel to aff(P_g). Multiplying by (1 − t)^e and letting t → 1 gives φ\[1](g) = dim(P_g)! vol(P_g) Q(1) / ind(P_g). Finally Q(1) = ∏_{λ≠1}(1 − λ) over the eigenvalues of ρ(g), because K ⊗ ℝ is the sum of the eigenspaces with λ ≠ 1, and that product is det(I − ρ(g))_{(M^g)^⊥}. This uses rational Ehrhart theory, which Stapledon recalls in his §2; it is cited, not proved here.

**An example.** For the unit square with the reflection g : (x, y) ↦ (1 − x, y), χ_mP(g) = m + 1 for even m and 0 for odd m, so φ\[t](g) = (1 + t²)/(1 + t). This is not a polynomial, and φ\[1](g) = 1. P_g is the segment x = 1/2, of index 2 and length 1, and det(I − ρ(g))_{(M^g)^⊥} = 2, so the displayed formula gives 1! · 1 · 2/2 = 1.

**Replay.** [computation] `src/replay_123.py` (standard library, exact rational arithmetic) computes φ\[1](g) three ways for every element of 14 finite groups acting on lattice polytopes of dimension at most 3, 80 elements in all. The series value comes from brute-force counts of the g-fixed lattice points of mP for m ≤ 30, independent of the proof. The paper's value is the displayed formula, with exact volumes and indices. The Lean route's value is the index formula, with the lexicographic cells computed explicitly and every box enumerated and compared with [F : Λ_S]. All three agree on every element, and every value is a positive integer. A deliberately wrong formula without the factor [K : (1 − g)N] disagrees on exactly the 19 elements where that index exceeds 1. 14 elements have ind(P_g) > 1, and for 6 elements φ\[t](g) is not a polynomial. Run on the repository's search runner on December 19, 2026 (run 50532176121, exit 0, 145 s). Planted defect: with one brute-force count increased by 1 (E1 and E3 only, m ≤ 8), the script reports mismatches and exits 1 (run 50532178369). The committed script differs from the one run only in its header comment; the planted run set its `SMOKE` and `PLANT` constants to true. The replay covers dimension at most 3, groups of order at most 12 and m ≤ 30. It tests the mathematics, not the Lean file, and it is not part of the gate. Sample rows:

| Polytope and element | r | e | ind(P_g) | Q(1) | [TN : rF] | [K : (1 − g)N] | dim(P_g)! vol(P_g) | φ\[1](g) | φ\[t](g) a polynomial |
|---|---|---|---|---|---|---|---|---|---|
| unit square, reflection (x, y) ↦ (1 − x, y) | 2 | 2 | 2 | 2 | 2 | 1 | 1 | 1 | no |
| triangle with S₃, 3-cycle | 3 | 1 | 3 | 3 | 3 | 1 | 1 | 1 | yes |
| cube [0, 1]³, central symmetry | 2 | 1 | 2 | 8 | 2 | 4 | 1 | 4 | yes |
| octahedron, 3-cycle of the axes | 3 | 2 | 1 | 3 | 3 | 1 | 2/3 | 2 | yes |
| an 8-point hexagon, the involution (x, y) ↦ (x + y + 1, −y − 2) | 2 | 2 | 1 | 2 | 2 | 1 | 5/2 | 5 | yes |
| a 12-point polytope, quarter turn about the axis x = y = 1/2 | 4 | 2 | 2 | 2 | 2 | 1 | 2 | 2 | no |
| the same, half turn | 2 | 2 | 2 | 4 | 2 | 2 | 2 | 4 | yes |

**Lean runs.** All on the repository's Lean sandbox (Lean v4.36.0 and the pinned Mathlib, network off), December 19, 2026.
- The proof as a single file, before it was split into modules: run 50529034191, exit 0, standard axioms. Planted defect, with the conclusion changed to the value n + 1/2: run 50529034053, exit 1. The independent statement review recompiled the same file from its bytes (run 50531182762, exit 0) and checked the definitions on examples: setups are satisfiable, `charpolyRev` is det(I − tA) on concrete matrices, and `HasValueAt1` gives the value 1 and refutes 2 for (1 + t²)/(1 + t) and admits no natural-number value for −1/(1 + t) (run 50531769654, exit 0). Its three false variants failed (run 50531415443, exit 1).
- The modules of this package, inlined into one file in dependency order after `Obstruction.lean` and `Statement.lean`, with the audit lines below: run 50533960916, exit 0. The same file with the conclusion changed to n + 1/2: run 50533994792, exit 1, the audit rejecting `conjecture123` for `sorryAx`.
- `lake build` of the package with the repository's other Lean (`lean.yml` run 50535124664, December 19, 2026): passed; the audit prints `[propext, Classical.choice, Quot.sound]` for all 11 Conjecture 12.3 theorems, `Stapledon123.conjecture123` included.

Audit output of run 50533960916:

```
Stapledon123.HasValueAt1.unique depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.gens_height depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.fixedLatticePoints_eq_coneSlice depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.cone_partition depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.coneSeries_mul depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.card_le_finrank depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.boxSet_ncard depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.charpolyRev_factor depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.detMov_natAbs depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.index_identity depends on: [propext, Classical.choice, Quot.sound]
Stapledon123.conjecture123 depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

No proof uses `native_decide`, `sorry` or any axiom beyond the standard three.

**Checks of the argument.** An independent Claude Opus 5.5 agent reviewed the formal statement against the rendered pages 11, 15, 17 and 37 and found it faithful, with caveats (a) and (b) above. Another Claude Opus 5.5 agent checked the proof step by step, adversarially, and found no error; caveats (c) and (d) and the replay come from that check. Both are model reviews. No human has refereed the argument, and Stapledon has not seen it.

**Prior work (checked December 19, 2026).** Proposition 6.4 of Stapledon's paper (Adv. Math. 226 (2011)) evaluates φ[t] at t = 1 as φ\[1](g) = dim(P_g)! vol(P_g) det(I − ρ(g))_{(M^g)^⊥} / ind(P_g), and Conjecture 12.3 asks that this be a non-negative integer for every g. Stapledon's Remark 6.5 notes that it holds when φ[t] is a polynomial. It was verified for simplices and the 0/1-cube (Stapledon), for permutahedra (Ardila, Supina and Vindas-Meléndez, [arXiv:1911.11159](https://arxiv.org/abs/1911.11159), Conjecture 5.7 and Proposition 5.9) and for hypersimplices (Elia, Kim and Supina, [arXiv:2205.05900](https://arxiv.org/abs/2205.05900); Clarke and Kölbl, [arXiv:2412.06524](https://arxiv.org/abs/2412.06524), [Forum Math. Sigma 13 (2025) e178](https://doi.org/10.1017/fms.2025.10124)). Clarke and Kölbl restate it as the first clause of their Conjecture 1.3 and describe it as open in general. Clarke's Part II ([arXiv:2610.17988v1](https://arxiv.org/abs/2610.17988v1), Remark 8.9) treats integrality as a separate open requirement even for involutions. Stapledon's later invariant-triangulation results ([arXiv:2311.17273v3](https://arxiv.org/abs/2311.17273v3), Theorem 1.5 and Remark 3.9) imply that the denominator of φ\[1](g) divides ord(g)^(dim P_g + 1) (our reading of its eq. (7); the paper does not state it), but do not give integrality. Recent work on Clarke's neighbouring Conjectures 8.5 and 8.7, including a Zenodo deposit by Zixuan He (December 13, 2026, since removed by Zenodo), concerns effectiveness and inequalities, not this integrality. As of December 19, 2026 we found no prior proof of the general statement. The search covered the December 2026 arXiv listings (by title), re-reads of the citing papers' full texts saved by an earlier check, alphaXiv, Semantic Scholar, OpenAlex, DataCite, Crossref, GitHub and several AI-result registries; Google Scholar and MathOverflow were not searched. The argument is short and elementary, so a specialist may find it routine, and we claim no more than that no prior record was found.

**Provenance.** The target is follow-up `f010` of the cited-open-conjectures experiment (`results/cited-open-conjectures/` on the `cited-open-conjectures` branch). Run `targets/f010-r1/` (GPT-6.2 Astra) argued that the conjecture is true, in the stop reason recorded in its `history.json`. Its argument goes through the volume of P_g, and its core is the index identity of step 5, in which det((1 − g)|_K) absorbs the index. Its `FINAL.md` is the pipeline's empty stub ("NO COUNTEREXAMPLE CONFIRMED"), because that pipeline reports only counterexamples. The Lean proof replaces the volume step by the lexicographic partition of steps 1 to 3 (suggested by Claude Fable 5.2 as advisor model), which needs no Ehrhart theory of rational polytopes.

## What is not claimed

- Addressed: Conjecture 12.2; Conjecture 12.4 in Stapledon's fixed-interior-point case; and that case under the stronger hypothesis of Clarke and Kölbl's Conjecture 1.5, that H*[t] is effective. Clarke and Kölbl did not pose that combination; it is our restriction. Conjecture 12.1 was already refuted by Chalmers's example, which is our Q (see the top). Conjecture 12.4 in general, and Conjecture 1.5 as printed, were already refuted, by Stapledon's Example 4.35 and by Clarke and Kölbl's hypersimplices, which they gave for that purpose. Conjecture 12.3 is proved, in the form stated in its section: Lean proves that φ[1](g) is a non-negative integer, and its equality with the displayed formula rests on Stapledon's Proposition 6.4, which is not formalized.
- For Conjecture 12.4, only weight vectors with Σw ≤ 40 in the cube ⊕ simplex construction were searched (hand check E8); a smaller witness of another shape may exist. For Conjecture 1.5 no search for a smaller witness was made.
- Both witnesses for the fixed-interior-point case are free sums engineered around the pole at t = −1, and neither has a G-invariant lattice triangulation (the square face z = 1 of the cube has none), so the variant of Conjecture 12.4 that also assumes such a triangulation (Stapledon's Question 4.36, arXiv:2311.17273v3, page 40; repeated by Clarke and Kölbl, pages 4 and 26) is untouched. That variant is the open question both later papers carry forward.
- The fixed-interior-point witnesses combine Stapledon's Example 7.6, his Proposition 6.12 and Ziegler's pole cancellation, so a specialist may regard them as a short corollary of those.
- No smaller group or polytope was searched for. For groups of order two, and for every cyclic group of prime order, the conjecture holds by Stapledon's remark.
- This is unrefereed, and has not been seen by Stapledon, Clarke or a specialist.
- For Conjecture 12.3, the positivity φ\[1](g) ≥ 1, the explicit formula [K : (1 − g)N] · Σ_S [TN : Λ_S] and the equality of det(I − tρ(g)) on M′ with (1 − t) det(I − tρ_M(g)) are written arguments, not Lean. The prior-work search for it did not cover Google Scholar or MathOverflow.

## Provenance

The witness was found by the frozen version-2 pipeline (run `targets/c0467-r1/` in `results/cited-open-conjectures/` on the `cited-open-conjectures` branch), then checked by hand.

The human input was a correction to the statement. The citing paper (Clarke, arXiv:2610.17988v1) works throughout with a group of order two ("From now on the group G = ⟨σ⟩ has order two", §2.2). In that setting Conjecture 12.2 holds automatically. A person wrote `targets/c0467/statement-corrected.md`, which restores Stapledon's standing hypothesis "Let G be a finite group …" from the original paper. Run c0467-r1 used that corrected statement and found the witness without further help.

## Prior work checked (December 2, 2026)

- **arXiv.** arXiv:1003.5875 is at version 3. An abstract search for "equivariant Ehrhart", newest first, found 11 papers. The newer full texts read were [2610.41529](https://arxiv.org/abs/2610.41529) (rational simplices; it mentions counterexamples to Conjecture 12.1, not 12.2), [2511.10373](https://arxiv.org/abs/2511.10373), [2409.01084](https://arxiv.org/abs/2409.01084) and [2312.14088](https://arxiv.org/abs/2312.14088). None of them settles Conjecture 12.2.
- **The papers that restate it.** All three (above) list Conjecture 12.2 as open. Other papers discuss Conjectures 12.1, 12.3 and 12.4 but not 12.2. These include Elia, Kim and Supina ([arXiv:2205.05900](https://arxiv.org/abs/2205.05900)), Stapledon ([arXiv:2311.17273](https://arxiv.org/abs/2311.17273)) and Clarke's Part I ([arXiv:2209.00755](https://arxiv.org/abs/2209.00755)).
- **Clarke's §9 (found by a literature audit on December 3, 2026).** The citing paper's own §9, "Other counterexamples" (pages 40–41), prints Chalmers's S₃ example (Example 9.1) and Ziegler's examples (Example 9.2). Both refute the Effectiveness Conjecture, Clarke's Conjecture 2.1, and so Conjecture 12.1; neither is about φ[1] or Conjecture 12.2. Example 9.1 is our Q. Credited at the top.
- **Chalmers's two papers**, read in full on December 3, 2026. Logan R. Chalmers, "Stapledon's effectiveness conjecture is false" (ResearchGate preprint, 2026, doi:10.13140/RG.2.2.10790.48962; two pages) proves the S₃ example and remarks that dimension four is minimal among reflexive counterexamples. Aran S. Ziegler and Logan R. Chalmers, "Stapledon's Effectiveness Conjecture Holds in Dimension Three and Fails in Dimension Four" (preprints.org 202611.1588, November 16, 2026, 85 pages) proves polynomiality implies effectiveness in dimension at most three and asks for the least dimension of a counterexample for a given group. Neither mentions Conjecture 12.2, 12.3 or 12.4, φ[1], joins or free sums.
- **A third paper, found December 4, 2026.** Logan R. Chalmers and Aran S. Ziegler, *Stapledon's Effectiveness Conjecture Is False: Polynomiality Does Not Guarantee Positivity in Equivariant Ehrhart Theory* (preprints.org 202612.0375, [doi:10.20944/preprints202612.0375.v1](https://doi.org/10.20944/preprints202612.0375.v1), posted December 3, 2026). Only its abstract, from Crossref, was read; preprints.org refused the full text (HTTP 403). The abstract concerns the effectiveness conjecture (Conjecture 12.1): a four-dimensional reflexive counterexample, "a height-two pyramid over a triangular prism" with S₃ permuting three coordinates, whose series is a polynomial of degree four with sign multiplicity −1 in its quadratic coefficient. That description matches our Q block. It ends: "Restriction to every cyclic subgroup is effective." It appears to repost the ResearchGate note above, with Ziegler added as an author and a different title; we have not compared the texts. The abstract mentions neither Conjecture 12.2 nor 12.4, φ[1], joins or free sums.
- **Citers from Google Scholar (December 3, 2026).** Google Scholar's citer lists, read on December 3, 2026, gave the works below. The thesis, Reiner and Rhoades, the FPSAC abstract, Juhász and Fehér, and Huang and Ramos had not been read before; the three Uchiumi papers on arXiv were reread. Each was grepped in full text for 12.2, 12.4, "Conjecture 12", "permutation representation", interior, join, "free sum" and "trivial representation", and every hit was read in context; the thesis pages quoted were read rendered. None settles Conjecture 12.2 or the fixed-interior-point case of Conjecture 12.4.
  - **Max Kölbl,** *Enumerative and algebraic invariants of lattice polytopes* (PhD thesis, Osaka University, 2025, [doi:10.18910/101775](https://doi.org/10.18910/101775), 119 pages; the introduction, the conjectures stated in Chapter 3, and Chapters 6 and 7 were read). Printed page numbers are given; the PDF's run 8 higher.
    - Its Conjecture 2 (page 26) restates Conjecture 12.2 as open, and Chapter 7, taken from Clarke and Kölbl ([arXiv:2412.06524](https://arxiv.org/abs/2412.06524)), confirms it for hypersimplices under Sₙ.
    - The introduction (page 2) paraphrases the conjecture with "polynomial" in place of "effective": "if the equivariant H*-series of a polytope is a polynomial, then H*[1] is a permutation representation". Our φ[t] is effective, hence a polynomial, so the witness refutes that reading too; Clarke's Example 9.1, our Q, already refutes it alone (see the top).
    - Conjectures 12.3 and 12.4 are not mentioned. Corollary 4 (page 88), "the trivial character does not appear in H*₁", is Clarke and Kölbl's hypersimplex example against Conjecture 12.4; a hypersimplex has no interior lattice point.
    - Chapter 6, taken from Clarke, Higashitani and Kölbl ([arXiv:2209.00755](https://arxiv.org/abs/2209.00755)), treats symmetric edge polytopes of cycle graphs. They are reflexive, so the origin is a G-fixed interior lattice point. In Theorems 15 and 16 (pages 59 and 61), for the dihedral group of order 2p and for a reflection, the trivial representation occurs in every coefficient of H*[t]. These examples support the fixed-interior-point case.
    - Example 10 (page 65) is a free sum, conv{e₁, e₂, e₃, −e₁ − e₂ − e₃} ⊕ [−1, 1]^(d−3), with σ acting by a coordinate reflection on the cube factor; its H*-series is (1 + t)^(d−3) times the simplex's, and effective. It lies in the standard lattice and has no pole at t = −1 to cancel, unlike our cube in its parity lattice.
  - **Victor Reiner and Brendon Rhoades,** *Harmonics and graded Ehrhart theory* ([arXiv:2407.06511v3](https://arxiv.org/abs/2407.06511v3)). Its join formula (Theorem 1.3(iii), page 6) is for the non-equivariant q-Ehrhart series. The equivariant q-Ehrhart series (§3.5) specialises to Stapledon's at q = 1 and is computed for examples, not for joins. Its "interior" hits are Ehrhart reciprocity.
  - **Ryo Uchiumi:** [arXiv:2605.05695](https://arxiv.org/abs/2605.05695), [arXiv:2508.10236](https://arxiv.org/abs/2508.10236) (J. Algebra, 2026), with Masahiko Yoshinaga [arXiv:2409.01084](https://arxiv.org/abs/2409.01084) (J. Algebra, 2025), and the FPSAC 2025 abstract *Permutation representations of classical Weyl groups on mod q lattices* (Séminaire Lotharingien de Combinatoire 93B, article 156). They concern the quasi-polynomiality of permutation characters on lattices mod q and on complements of hyperplane arrangements. Their "interior" hits are Ehrhart reciprocity, and none discusses Conjecture 12.2 or 12.4.
  - **András P. Juhász and László M. Fehér** ([arXiv:2509.01725](https://arxiv.org/abs/2509.01725)) and **Yifeng Huang and Eric Ramos** ([arXiv:2507.09746](https://arxiv.org/abs/2507.09746)) cite Stapledon only in passing: for quasi-polynomial orbit counts, and as background on equivariant Hilbert series.
- **Other recent work on Clarke's paper (December 3, 2026).** None of these mentions Conjecture 12.2 or 12.4, joins or free sums, and none is refereed.
  - Elias Badalov, *An order-two polytope with effective dilates exactly from the second onward* (figshare preprint, [doi:10.6084/m9.figshare.35185750.v1](https://doi.org/10.6084/m9.figshare.35185750.v1), December 2, 2026), shows that the dilates mP of Clarke's Example 5.6 are effective exactly for m ≥ 2, against the dichotomy suggested by Clarke's Question 8.8.
  - Jaime Nistal's Conjecture Lab ([n1stal/conjecture-lab](https://github.com/n1stal/conjecture-lab), entry "Clarke odd effective dilates and balanced realization", December 2, 2026) claims the odd case of Clarke's Conjecture 8.7, the same answer to Question 8.8, and a proof of Conjecture 8.5 by reduction to Clarke's Corollary 4.4. [Linked-Liszt/formal-math-exploration](https://github.com/Linked-Liszt/formal-math-exploration) (posted December 2, 2026) also claims Conjecture 8.5 by reduction to Corollary 4.4, the odd case of Conjecture 8.7, a negative answer to Question 6.7 and the Example 5.6 answer to Question 8.8. By Clarke's Remark 8.9, Conjecture 8.5 would answer his polynomial question (see the top) positively for groups of order two.
  - Tony Maccagnano and Hamshika Rajkumar, *Computations in equivariant Ehrhart theory* (Indiana University–Bloomington REU report, summer 2026, [PDF](https://math.indiana.edu/undergraduate/reu-summer-research-program/past-reu/2026/2026projects/maccagnano-rajkumar.pdf)), prove the Effectiveness Conjecture for the cross-polytope and study the symmetric edge polytope of K_n.
- **lefttosolve.** lefttosolve.com/p/arxiv-1003.5875 and /p/arxiv-2610.17988 return 404.
- **GitHub.** An issue search for the arXiv id finds only the-omega-institute/trureturing #26306 and #26354, which are Clarke's Conjectures 8.7 and 8.5. A code search for "equivariant Ehrhart" with "Conjecture 12.2" finds nothing.
- **From the hand check (not repeated here).** Nothing was found in mxym/math, Javiops/conjeturas-resultados, 1337isnot1337/solved-conjectures, s66lem/conjectures, kolinhuang0427/open-math-results or PrincipiaMathOrg. Linked-Liszt/formal-math-exploration covers only Clarke's questions. Zenodo and DataCite had nothing.

## Credit

Conjecture 12.2 and the setting are due to Alan Stapledon. The citation is due to Oliver Clarke. The Q block is Logan R. Chalmers's counterexample to Conjecture 12.1, as printed by Clarke in Example 9.1. The witness was found by an automated search, after a person corrected the statement, and checked by hand; not refereed. The Lean proof for Conjecture 12.2 was drafted with GPT-6.2 Astra (OpenAI) and Claude Opus 5.5 (Anthropic).

Conjecture 12.4 and its fixed-interior-point special case are due to Alan Stapledon, and so are the cube E (his Example 7.6) and the free-sum formula it fits (his Proposition 6.12). The 34-dimensional witness was found by the automated run f011-r1 on a statement a person wrote for the special case; the hand check (E8 in `results/cited-open-conjectures/hand-checks.md`) confirmed it and found the 17-dimensional instance formalised here. Not refereed. The Lean proof for Conjecture 12.4 was drafted with Claude Opus 5.5 (Anthropic).

Conjecture 1.5 is Stapledon's Conjecture 12.4 as stated by Oliver Clarke and Max Kölbl, with H*[t] assumed an effective polynomial; they state it in order to refute it, and they do not pose the fixed-interior-point case. That case is Stapledon's (2010); adding their effectiveness hypothesis to it is our restriction. The pole-cancelling device (h*_Q(−1) = 0 cancelling the factor 1 + t of det(I − tσ)) is Aran S. Ziegler's (Zenodo 23202549; Clarke's Example 9.2). The 19-dimensional witness was found by the automated run f013-r1 (GPT-6.2 Astra, OpenAI) on a statement a person wrote for this case, and confirmed by hand check E13 in `results/cited-open-conjectures/hand-checks.md`. Not refereed. The Lean proof for Conjecture 1.5 was drafted with Claude Opus 5.5 (Anthropic) and GPT-6.2 Astra (OpenAI).

Conjecture 12.3 and the setting are due to Alan Stapledon, and so is Proposition 6.4, which links φ[1](g) to the displayed formula. The lattice-index identity at the core of the proof (step 5) was found by the automated run f010-r1 (GPT-6.2 Astra, OpenAI). The volume-free route through a lexicographic partition of the fixed cone was suggested by Claude Fable 5.2 (Anthropic), acting as the session's advisor model, and re-derived by Claude Opus 5.5 (Anthropic); the Lean statement and proof, and this packaging, are by Claude Opus 5.5. The statement review, the adversarial hand check, the replay and the prior-work search were done by separate Claude Opus 5.5 agents. Model reviews only: no human has refereed the argument.
