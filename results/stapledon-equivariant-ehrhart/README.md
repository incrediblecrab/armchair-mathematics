# Equivariant Ehrhart theory: an effective φ[t] whose φ[1] is not a permutation representation

**Witness:** G = S₃ × C₅ = S₃ × ⟨z⟩ acting on the lattice polytope P = conv((Q, 0) ∪ (0, R)) ⊂ L_Q ⊕ L_R, of dimension 14 at height 1.
- **Q.** L_Q = ℤ³ ⊕ ℤ ⊕ ℤ with coordinates (x, w, h) and height h. Q = conv{(0, 1, 1), (−e_i, −1, 1), (u − e_i, −1, 1) : i = 1, 2, 3}, with u = (1, 1, 1). S₃ permutes x, and z acts trivially.
- **R.** L_R = {(a, b) ∈ ℤ⁵ ⊕ ℤ⁵ : Σa_i and Σb_i even}, with height (Σa_i + Σb_i)/2, and R = conv(2f₁, …, 2f₁₀). z rotates both five-coordinate blocks one step, and odd elements of S₃ exchange the blocks.

Its equivariant h*-series φ[t] is effective, but φ[1] takes the values 18, 12 and 6 at (g, z) for g the identity, a transposition and a 3-cycle. That makes the S₃-sign multiplicity (18 − 3·12 + 2·6)/6 = −1, so φ[1] is not a permutation representation.

**In plain words:** Let a finite group act on a lattice polytope. Counting the lattice points of each dilate, element by element, gives a sequence of characters of the group, and these are packaged into one series of characters, the equivariant h*-series φ[t]. In 2010 Alan Stapledon conjectured that if every coefficient of φ[t] is the character of an honest representation, then their sum φ[1] is the character of the group permuting some finite set. He noted that this holds automatically for cyclic groups of prime order. It fails for the group S₃ × C₅ acting on a 14-dimensional polytope built as the join of two simple ones. Every coefficient of φ[t] is an honest representation, but no finite set can have φ[1] as its count of fixed points. The obstruction is checked in Lean. The computation of φ[t] from the polytope is exact, but it is a computer calculation, not a Lean proof.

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

`lean/` is a Lake project on the repository's pin (Lean v4.33.1, Mathlib 0df444a360ea). **It is partial.** It proves the obstruction that makes φ[1] fail to be a permutation representation. It does not prove that the witness polytope has this φ[t], or that φ[t] is effective.

**What is formal.** `StapledonEhrhart/Obstruction.lean`:

- `IsPermutationCharacter f`: there is a finite G-set X with f(g) = #{x ∈ X | g • x = x} for every g, using Mathlib's `MulAction`. This is the conclusion of Conjecture 12.2 read through characters.
- `fixed_iff`: in G = S₃ × C₅ (`Perm (Fin 3) × Multiplicative (ZMod 5)`), (p, z) fixes x exactly when (p, 1) and (1, z) both do.
- `stab_sign_sum_nonneg`: summed over the stabiliser of x in S₃, the sign is nonnegative.
- `sign_sum_nonneg`: for every finite G-set X, Σ_{p ∈ S₃} sign(p) · #X^{(p, z)} ≥ 0.
- `phi1` is the class function with the values of φ[1] above. `phi1_sign_sum` computes its signed sum at z as −6, by `decide +kernel`.
- `not_isPermutationCharacter_phi1`: `phi1` is not a permutation character.

**What is computation, and what is written.**
- *Computation:* the values of φ[1], and the effectiveness of φ[t] (the gate and the hand check).
- *Written:*
  - the factorisation φ_P = φ_Q · φ_R;
  - the claim that finitely many fixed-point counts determine each series (Ehrhart quasi-polynomials of the fixed polytopes).

**Why not full.** A full statement would quantify over finite groups acting on lattices and over lattice polytopes, and define φ[t] through equivariant Ehrhart series. Refuting it would mean proving, for all 30 group elements and all dilations m, the lattice-point counts of the fixed polytopes of a 14-dimensional polytope. Mathlib has no Ehrhart theory, no generating functions for lattice points in rational polytopes, and no quasi-polynomiality theorem. Proving effectiveness would also need the 15 irreducible characters of S₃ × C₅ as characters of explicit representations. We judged this not feasible here.

`StapledonEhrhart/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. Its output on GitHub Actions (December 2, 2026), compiling the modules as one file in the repository's Lean sandbox:

```
Stapledon122.fixed_iff depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.stab_sign_sum_nonneg depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.sign_sum_nonneg depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.sign_sum_nonneg_of_isPermutationCharacter depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.phi1_sign_sum depends on: [propext, Classical.choice, Quot.sound]
Stapledon122.not_isPermutationCharacter_phi1 depends on: [propext, Classical.choice, Quot.sound]
```

Planted defects: the same file with the signed sum claimed as +6 is rejected by `decide`, and a `sorry` theorem fails the audit (exit 1).

## What is not claimed

- Only Conjecture 12.2 is addressed. Conjectures 12.1, 12.3 and 12.4 are not addressed here.
- No smaller group or polytope was searched for. For groups of order two, and for every cyclic group of prime order, the conjecture holds by Stapledon's remark.
- This is unrefereed, and has not been seen by Stapledon, Clarke or a specialist.

## Provenance

The witness was found by the frozen version-2 pipeline (run `targets/c0467-r1/` in `results/cited-open-conjectures/` on the `cited-open-conjectures` branch), then checked by hand.

The human input was a correction to the statement. The citing paper (Clarke, arXiv:2610.17988v1) works throughout with a group of order two ("From now on the group G = ⟨σ⟩ has order two", §2.2). In that setting Conjecture 12.2 holds automatically. A person wrote `targets/c0467/statement-corrected.md`, which restores Stapledon's standing hypothesis "Let G be a finite group …" from the original paper. Run c0467-r1 used that corrected statement and found the witness without further help.

## Prior work checked (December 2, 2026)

- **arXiv.** arXiv:1003.5875 is at version 3. An abstract search for "equivariant Ehrhart", newest first, found 11 papers. The newer full texts read were [2610.41529](https://arxiv.org/abs/2610.41529) (rational simplices; it mentions counterexamples to Conjecture 12.1, not 12.2), [2511.10373](https://arxiv.org/abs/2511.10373), [2409.01084](https://arxiv.org/abs/2409.01084) and [2312.14088](https://arxiv.org/abs/2312.14088). None of them settles Conjecture 12.2.
- **The papers that restate it.** All three (above) list Conjecture 12.2 as open. Other papers discuss Conjectures 12.1, 12.3 and 12.4 but not 12.2. These include Elia, Kim and Supina ([arXiv:2205.05900](https://arxiv.org/abs/2205.05900)), Santos and Stapledon ([arXiv:2311.17273](https://arxiv.org/abs/2311.17273)) and Clarke's Part I ([arXiv:2209.00755](https://arxiv.org/abs/2209.00755)).
- **lefttosolve.** lefttosolve.com/p/arxiv-1003.5875 and /p/arxiv-2610.17988 return 404.
- **GitHub.** An issue search for the arXiv id finds only the-omega-institute/trureturing #26306 and #26354, which are Clarke's Conjectures 8.7 and 8.5. A code search for "equivariant Ehrhart" with "Conjecture 12.2" finds nothing.
- **From the hand check (not repeated here).** Nothing was found in mxym/math, Javiops/conjeturas-resultados, 1337isnot1337/solved-conjectures, s66lem/conjectures, kolinhuang0427/open-math-results or PrincipiaMathOrg. Linked-Liszt/formal-math-exploration covers only Clarke's questions. Zenodo and DataCite had nothing.

## Credit

Conjecture 12.2 and the setting are due to Alan Stapledon. The citation is due to Oliver Clarke. The witness was found by an automated search, after a person corrected the statement, and checked by hand; not refereed.
