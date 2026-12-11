# Mattheus's conjecture: p points in F_p³ not in a plane determine at least p + 2 directions

**A conjecture from a thesis, cited in two 2026 papers.** Sam Mattheus, *Finite Geometry and Friends: tilings in abelian groups and combinatorics in spherical buildings*, Ph.D. thesis, Vrije Universiteit Brussel, May 2022 ([PDF](https://sammattheus.wordpress.com/wp-content/uploads/2022/07/thesis-sam-mattheus.pdf)), Conjecture 6.2.7. Haihua Deng, Weicong Li and Weiye Zhang, *The strong cylinder conjecture and Rédei's factorization conjecture in three dimensions*, [arXiv:2611.11414v1](https://arxiv.org/abs/2611.11414v1) (math.CO, November 8, 2026), page 2, use it as the hypothesis of a conditional result; Gergely Kiss, Ádám Markó, Zoltán Lóránt Nagy and Gábor Somlai, *Cylinder type and p-divisible sets in F_p³*, [arXiv:2601.09910v1](https://arxiv.org/abs/2601.09910v1) (math.CO, January 14, 2026), state it as Conjecture 7.2 and write that "it is not yet known whether the statement is true or false" (page 15).

**Result.** Every set of p points in F_p³ (p prime) that lies in no affine plane determines at least p + 2 directions; Lean checks this lower bound. This settles Conjecture 6.2.7 of S. Mattheus's 2022 thesis as cited in arXiv:2611.11414v1 (bound p + 1) and in arXiv:2601.09910, Conjecture 7.2 (which already suggests p + 2). The bound is attained for every p ≡ 1 (mod 3) by {0} ∪ He₁ ∪ He₂ ∪ He₃, H the subgroup of F_p^× of order (p − 1)/3 (an example already in Mattheus's thesis, Example 6.2.6, and in Ball, Gács and Sziklai; counted by hand and recomputed for seven primes, not in Lean), and is not attained for p = 5, where the minimum is 8.

**Where the proof comes from.** The proof is a corollary of Section 7 of Deng, Li and Zhang, arXiv:2611.11414v1: Lemmas 7.2 and 7.3 and the proof of Proposition 7.4, with the second factor replaced by the product of direction forms, a substitution found by GPT-6.2 Astra (run c0098-r1), which had the paper's full text. No new technique is claimed. The paper cites the conjecture only as the hypothesis of Mattheus's conditional route to Rédei's factorization conjecture, which the paper itself proves by another route (its Theorem 1.2), and it does not draw this conclusion.

**Lean-validated.** The package compiles on GitHub Actions with only the three standard axioms, as one file in the repository's Lean sandbox (run 48668418891; see [Lean](#lean)). The package's own Lake build in `lean.yml` passed on its branch (run 48674854093) and on main after the merge (run 48690578347), with the same audit lines.

**In plain words.** Two points x ≠ y of the three-dimensional space over the field with p elements determine the direction of the line through them. Take p points, not all in one plane. How few directions can they determine? Mattheus conjectured at least p + 1, and Kiss, Markó, Nagy and Somlai added "possibly at least p + 2". The answer is at least p + 2, and for p ≡ 1 (mod 3) a set from Mattheus's thesis shows that p + 2 cannot be improved. The argument is the polynomial method of Section 7 of Deng, Li and Zhang, which already contains every step; it needs one different polynomial.

## The statement

Read from the rendered pages.

- Thesis, page 35: "**Conjecture 6.2.7.** *A non-planar set of p points in AG(3, p) determines at least p + 1 directions.*" Followed by: "For p = 2, 3 the theorem is vacuous, while for p = 5, 7 it can be checked by hand since four non-planar points already determine six directions."
- Thesis, page 35, Example 6.2.6: "For p ≡ 1 (mod 3), consider the set X = {x ∈ F_q | x^{(p−1)/3} = 1} ∪ {0} and take S = {(x, 0, 0, 1), (0, x, 0, 1), (0, 0, x, 1) | x ∈ X} ⊆ AG(3, p), written in projective coordinates, where π_∞ : X₄ = 0. The directions determined by S are the points (−1, x, 0, 0), x ∈ X and their cyclic permutations (in the first three coordinates), which gives a total of p + 2 determined directions."
- Thesis, page 36: "Conjecture 6.2.7 can be restated as saying that a spanning blocking set of Rédei-type in PG(3, p) has size at least 2p + 1. We are far from a solution, and Metsch notes that 'this problem seems to be very difficult in general.'"
- arXiv:2611.11414v1, page 1: "Two distinct points x, y ∈ F_p^m determine the direction F_p(y − x)." Page 3, Definition 2.1: "Let V = F_p³. A direction in V is a one-dimensional subspace L ≤ V."
- arXiv:2611.11414v1, page 2: "Mattheus [28, Conjecture 6.2.7 and Theorem 6.2.11] gave a conditional reduction of Rédei's problem. If every nonplanar set of p points in F_p³ determines at least p + 1 directions, then the larger factor has at least p + 1 undetermined directions whenever the smaller factor spans F_p³."
- arXiv:2601.09910v1, page 15: "We emphasize that it is not yet known whether the statement is true or false", then "**Conjecture 7.2** ([25], Conjecture 6.2.7). *Directional dichotomy for sets of size p.* Let A ⊆ F_p³ with |A| = p. Then either (i) A is contained in a plane, or (ii) A determines at least p + 1 (possibly at least p + 2) directions." Reference [25] is the thesis.

A plane of AG(3, p) = F_p³ is a translate a + W of a two-dimensional subspace W, and a non-planar set is one contained in no such plane. With at most three points every set lies in a plane, so the statement is empty for p = 2 and p = 3, as the thesis says.

## The proof

Let A ⊆ F_p³ have p points and lie in no plane. Then for every u ≠ 0 the values u·s, s ∈ A, are not all equal, since otherwise A would lie in the plane u·x = c. Work in R = F_p[X₁, X₂, X₃], write s·X for the linear form of s, and put M_j = Σ_{s∈A} (s·X)^j, so M₀ = p = 0.

1. **A first nonzero moment.** Some M_r ≠ 0 with 1 ≤ r ≤ p − 2; take r least, so M_j = 0 for j < r. Choose u ≠ 0 orthogonal to y − x for two points x ≠ y of A. If M_j(u) = 0 for 0 ≤ j ≤ p − 2, every fiber count #{s ∈ A : u·s = t} is congruent to −Σ_s (u·s)^{p−1} modulo p, so all p counts are congruent. They sum to p and one of them, the fiber of u·x, is at least 2. If their common residue were nonzero, all p counts would be positive, hence all equal to 1; so they are all divisible by p, and the fiber of u·x is all of A: u·s is constant on A, a contradiction. (The paper's Lemma 7.2 states the same range, 1 ≤ r ≤ p − 2, and its proof, through Rédei's theorem, gives r ≤ (p − 1)/2; Lean uses the elementary argument above.)
2. **Vanishing.** Suppose A determines d ≤ p + 1 directions. Choose a nonzero v in each and let G = ∏_v (v·X), a form of degree d. If G(u) ≠ 0, then u is orthogonal to no difference of two points of A, so s ↦ u·s is injective on A, hence a bijection onto F_p, and M_r(u) = Σ_{t∈F_p} t^r = 0 because 1 ≤ r ≤ p − 2. So H = M_r G is a nonzero form of degree n = r + d ≤ 2p − 1 that vanishes at every point of F_p³.
3. **Determinant form.** A form of degree at most 2p − 1 vanishing on F_p³ is Σ_i X_i^p V_i with Σ_i X_i V_i = 0, and then V = X × W, so H = det(X^[p], X, W) with X^[p] = (X₁^p, X₂^p, X₃^p) and W homogeneous of degree e = r + d − p − 1 ≤ r. (The paper reaches the same form through the vanishing ideal of PG(2, p), its (7.17)–(7.18), which it cites from Bayer-Fluckiger and Serre with a proof in Mercier and Rolland; Lean proves only the low-degree case it needs.)
4. **Divisibility.** For every difference v = y − x of two points of A, v·X divides G, hence H, and this forces v·X to divide v·W, as in the paper's (7.20).
5. **Interpolation.** There is a polynomial P(T) with coefficients in R such that P(s·X) = s·W for every s ∈ A. The node differences (y − x)·X are linear forms, two of them are either proportional or coprime, and on each line of A the data are affine in the node by step 4. This is the first half of the paper's Lemma 7.3.
6. **The vector is radial.** Since e ≤ r, P can be cut to degree at most e in T. For 1 ≤ k + 1 < r, applying the derivation Σ_i W_i ∂/∂X_i to M_{k+1} = 0 gives Σ_s (s·X)^k (s·W) = 0, and with M_r ≠ 0 this kills the coefficients of T^j for 2 ≤ j ≤ e. So s·W = c₀ + c₁ (s·X) on A, the differences of points of A span F_p³, and W = qX. Then H = det(X^[p], X, qX) = 0, a contradiction. This is the second half of Lemma 7.3.

So d ≥ p + 2. The bound d ≤ p + 1 is used in step 6, through e ≤ r, and in Lean also in step 3, through n ≤ 2p − 1.

**Where this sits in the paper.** Proposition 7.4 (pages 40 and 41) takes a factorization A ⊕ B = F_p³ with |A| = p, F = M_{A,r} and G = M_{B,d} with d ≤ p − 1; the tiling (its Lemma 7.1) makes FG vanish on F_p³, the low degree of G gives (a − a′)·X | G, and (7.19) gives e = r + d − p − 1 ≤ r − 2. Lemma 7.3 (page 38) is stated for "0 ≤ e ≤ r". Replacing G by the product of the direction forms of A removes the tiling: the vanishing is step 2, and the divisibility holds by construction. The degree d ≤ p + 1 gives e ≤ r, the whole range in which Lemma 7.3 is stated, and so its slack beyond what Proposition 7.4 uses is exactly what this corollary needs.

## Sharpness and small primes

**The family.** For p ≡ 1 (mod 3) let H ≤ F_p^× have order (p − 1)/3 and S = {0} ∪ He₁ ∪ He₂ ∪ He₃. It has 1 + 3(p − 1)/3 = p points and contains 0, e₁, e₂, e₃, so it lies in no plane. Its directions are the three axes and the spans of e_i − te_j for i < j and t ∈ H, which are distinct: 3 + 3(p − 1)/3 = p + 2. This is Mattheus's Example 6.2.6 in affine coordinates. The same set is the extremal example of Simeon Ball, András Gács and Peter Sziklai, *On the number of directions determined by a pair of functions over a prime field*, J. Combin. Theory Ser. A 115(3) (2008) 505–516, [doi:10.1016/j.jcta.2007.08.001](https://doi.org/10.1016/j.jcta.2007.08.001): page 11 of the authors' version (dated July 24, 2007) has "Let E = {e ∈ F_q | e^{(q−1)/3} = 1} ∪ {0}. Then the set S = {(e, 0, 0), (0, e, 0), (0, 0, e) | e ∈ E} is a set of q points", used there to show that their main bound has "the right order of magnitude" (M(f, g) = 2(q − 1)²/9 − 1); they do not count its determined directions.

**Computations.** A referee's Python script on GitHub Actions (run 48659987377), supporting evidence and not part of the proof; the script is not in the repository.

- p = 2 and p = 3: none of the p-point sets is nonplanar.
- p = 5, exhaustive: all 9,381,251 five-point sets containing 0 (every five-point set has such a translate, and translation changes neither planarity nor directions). 9,052,000 are nonplanar; they determine 8 (2,790,000 sets), 9 (1,860,000) or 10 (4,402,000) directions, so the minimum is 8 = p + 3, and p + 2 is not attained. A witness is {(0,0,0), (0,0,1), (0,0,2), (0,1,0), (1,0,0)}: one direction inside the line x = y = 0, three from each of (0,1,0) and (1,0,0) to that line, and (1,−1,0).
- The family: exactly p + 2 directions and nonplanar for p = 7, 13, 19, 31, 37, 43 and 61.

Whether p + 2 is attained for some p ≡ 2 (mod 3) with p > 5 is not established here.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full** for the lower bound, stated from the definitions above. Sharpness is not in Lean.

**The formal statement** (`MattheusDirections/Main.lean`):

```lean
theorem directions_ge_p_add_two (p : ℕ) [Fact p.Prime] (A : Finset (Fin 3 → ZMod p)) (hcard : A.card = p)
    (hnonplanar : ¬ ∃ (a : Fin 3 → ZMod p) (W : Submodule (ZMod p) (Fin 3 → ZMod p)),
      Module.finrank (ZMod p) W = 2 ∧ ∀ x ∈ A, x - a ∈ W) :
    p + 2 ≤ Set.ncard {L : Submodule (ZMod p) (Fin 3 → ZMod p) |
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = Submodule.span (ZMod p) {y - x}}

theorem mattheus_conjecture (p : ℕ) [Fact p.Prime] (A : Finset (Fin 3 → ZMod p)) (hcard : A.card = p)
    (hnonplanar : ¬ ∃ (a : Fin 3 → ZMod p) (W : Submodule (ZMod p) (Fin 3 → ZMod p)),
      Module.finrank (ZMod p) W = 2 ∧ ∀ x ∈ A, x - a ∈ W) :
    p + 1 ≤ Set.ncard {L : Submodule (ZMod p) (Fin 3 → ZMod p) |
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = Submodule.span (ZMod p) {y - x}}
```

- F_p is `ZMod p` with `p` prime, F_p³ is `Fin 3 → ZMod p`, and a set of p points is a `Finset` with `card = p`.
- Nonplanar: there are no point `a` and two-dimensional subspace `W` with `x - a ∈ W` for every `x ∈ A`, that is, A lies in no plane a + W.
- A direction is a one-dimensional subspace, as in Definition 2.1, and the direction of x ≠ y is `Submodule.span (ZMod p) {y - x}`, the paper's F_p(y − x). The directions are counted with `Set.ncard`, which is 0 on an infinite set, so a lower bound p + 2 > 0 cannot hold by that convention; the set is finite in any case, as the image of the pairs of points of A.
- Lean does not exhibit a nonplanar set. There is none for p = 2 and p = 3, where the theorems hold vacuously, as in the thesis.

**The theorems** (all in `MattheusDirections/Main.lean`, namespace `MattheusDirections`).

| Theorem | What it proves |
|---|---|
| `nonplanar_dot` | nonplanarity in functional form: for every u ≠ 0, the values u·s on A are not all equal |
| `fibre_count_const`, `fibre_const`, `exists_moment` | step 1: some M_r ≠ 0 with 1 ≤ r ≤ p − 2 and M_j = 0 for j < r |
| `exists_dirs`, `lin_dvd_prodlin`, `vanish` | step 2: fewer than k directions give fewer than k vectors covering every difference, each difference form divides G, and M_r G vanishes on F_p³ |
| `weak_form` | step 3: a form of degree n ≤ 2p − 1 vanishing on F_p³ is Σ X_i^p V_i with Σ X_i V_i = 0 |
| `koszul`, `det_form` | step 3: V = X × W, and H = 0 or H = det(X^[p], X, W) with W homogeneous of degree n − p − 1 |
| `plane_dvd` | step 4: v·X dividing det(X^[p], X, W) forces v·X to divide v·W |
| `line_dvd`, `prod_dvd_of_classes`, `interp` | step 5: the interpolant with polynomial coefficients |
| `moment_deriv`, `trunc`, `top_zero`, `radial` | step 6: W = qX when e ≤ r |
| `directions_ge_p_add_two` | at least p + 2 directions |
| `mattheus_conjecture` | at least p + 1 directions, Conjecture 6.2.7 |

**Audit.** `MattheusDirections/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide`. Its output on GitHub Actions (December 10, 2026), compiling the two modules `Main` and `Audit` concatenated in import order as one file, each in its own section, in the repository's Lean sandbox (Lean and Mathlib v4.36.0, run 48668418891, exit 0):

```
MattheusDirections.plane_dvd depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.exists_moment depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.weak_form depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.koszul depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.det_form depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.interp depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.moment_deriv depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.radial depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.nonplanar_dot depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.exists_dirs depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.vanish depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.directions_ge_p_add_two depends on: [propext, Classical.choice, Quot.sound]
MattheusDirections.mattheus_conjecture depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The package's own Lake build in `lean.yml` passed on its branch (run 48674854093) and on main after the merge (run 48690578347), with the same audit lines. Before the theorem was renamed and the file split into modules, the same proof text compiled as one file in run 48666979287 (exit 0, both theorems on the three standard axioms).

**Planted defect.** The same file with the bound of `directions_ge_p_add_two` raised to p + 3 (in its statement and in its call `exists_dirs A (p + 3)`, with the one-line proof of `mattheus_conjecture` adapted) was compiled in the same sandbox and failed, as it should (run 48668422415, exit 1). Lean rejects the two steps that use d ≤ p + 1, the degree bound n + 1 ≤ 2p passed to `weak_form` and e ≤ r passed to `radial` ("omega could not prove the goal"), and the audit then fails:

```
Submitted.lean:1174:0: error: MattheusDirections.directions_ge_p_add_two depends on sorryAx, which is not one of propext, Classical.choice, Quot.sound
Submitted.lean:1175:0: error: MattheusDirections.mattheus_conjecture depends on sorryAx, which is not one of propext, Classical.choice, Quot.sound
```

The other eleven audited theorems keep the three standard axioms. The altered statement is false: for p = 7 the family above has 9 < 10 directions. The same change to the file before the rename also failed (run 48666978969, exit 1).

## What is not claimed

- **Not sharpness in Lean.** That p + 2 is attained for p ≡ 1 (mod 3) rests on the hand count above (Mattheus's Example 6.2.6) and on computation for seven primes. The minimum is known here only for p = 5 (8, exhaustive) and for p ≡ 1 (mod 3) (p + 2). For p ≡ 2 (mod 3), p ≥ 11, it is not established here.
- **Not blocking sets.** The thesis restates Conjecture 6.2.7 for spanning blocking sets of Rédei type in PG(3, p) (page 36). The restatement and its strengthening were not checked.
- **Not Rédei's conjecture.** Mattheus's Theorem 6.2.11 derives Rédei's factorization conjecture in F_p³ from Conjecture 6.2.7 and a weaker cylinder conjecture. Deng, Li and Zhang prove Rédei's conjecture directly (their Theorem 1.2), so nothing new follows for it.
- **Not a new technique.** Every step is in Section 7 of arXiv:2611.11414v1 or is elementary; see Where the proof comes from.
- **Not refereed.** The proof was checked by one independent referee and by Lean, not by peer review.

## Prior work checked (December 10, 2026)

No record was found that proves Conjecture 6.2.7 or the bound p + 2. The sharpness example is known (Mattheus, Example 6.2.6; Ball, Gács and Sziklai). No search proves novelty, and the source's authors may well know the corollary, since the slack in their Lemma 7.3 is exactly what it needs.

- **The citing papers.** arXiv:2611.11414 and arXiv:2601.09910 each have one version (v1). Section 7 of arXiv:2611.11414v1 was read in full, and neither it nor Remark 7.5 forms a product over determined directions or states a bound on their number. arXiv:2601.09910 has a journal version in Finite Fields and Their Applications ([doi:10.1016/j.ffa.2026.102956](https://doi.org/10.1016/j.ffa.2026.102956)) whose Crossref reference list matches the arXiv version; its body could not be read, so a note added in proof cannot be excluded.
- **The thesis and the classical literature.** The thesis states the problem open (page 36, quoted above). The main theorem of Ball, Gács and Sziklai bounds undetermined parallel classes of lines; converted by hand it gives only about 7p/9 determined directions, not p + 1. The survey of J. De Beule et al., *Direction problems in affine spaces* ([arXiv:1409.6960](https://arxiv.org/abs/1409.6960)), Section 4, reports only that theorem for q points in AG(3, q). Not obtained: Heim (Discrete Math. 174, 1997) and Metsch's survey (J. Geom. 76, 2003) on spanning blocking sets.
- **Later work.** The three works that OpenAlex lists as citing arXiv:2601.09910 (arXiv:2611.11414, Bartoli and Giannoni's [arXiv:2610.16803](https://arxiv.org/abs/2610.16803), and Sziklai's [arXiv:2611.12153](https://arxiv.org/abs/2611.12153)) were read or searched in full text: none proves the bound. Sziklai's [arXiv:2611.12055](https://arxiv.org/abs/2611.12055) concerns AG(2, p). Semantic Scholar listed no citing work for either arXiv paper, but its index lags: it does not list arXiv:2611.11414 among the citers of arXiv:2601.09910. arXiv searches for "cylinder conjecture", for Rédei with tilings, factorization or directions, and for Mattheus, and the listings of Sziklai and of the source's authors, found nothing newer on this.
- **AI-result records and repositories.** GitHub issue, pull request and code searches for the arXiv identifiers, "Mattheus", "Conjecture 6.2.7", "cylinder conjecture", "Rédei" and "directions determined" in the-omega-institute, 1337isnot1337/solved-conjectures, lefttosolve2/open-math-agents, beatarxiv/beatarxiv (whose issue search returned nothing even for a control query, so its file tree was read by name instead) and other repositories that record AI results, and the repository names of the lean4human organization, found nothing on this statement. lefttosolve.com has no page for either paper. The Nullius Labs results log (9 published, 19 queued) has nothing on it.
- **Data repositories.** DataCite, Zenodo and figshare searches for the identifiers, Mattheus, Conjecture 6.2.7, "cylinder conjecture", Rédei and direction counts found nothing on this. The nearest record, a Zenodo deposit of December 10, 2026 on spectral sets in F_p³ ([doi:10.5281/zenodo.25061668](https://doi.org/10.5281/zenodo.25061668)), was searched in full and has no direction bound for p-point sets.

## Credit

The conjecture is Sam Mattheus's, and so is the example showing that p + 2 cannot be improved for p ≡ 1 (mod 3); the same set appears earlier in the work of Simeon Ball, András Gács and Peter Sziklai. Gergely Kiss, Ádám Markó, Zoltán Lóránt Nagy and Gábor Somlai suggested the bound p + 2. Every lemma of the proof is from Section 7 of Haihua Deng, Weicong Li and Weiye Zhang (Lemmas 7.2 and 7.3 and the proof of Proposition 7.4). The substitution of the product of direction forms for the paper's second factor, which turns that argument into a proof of the conjecture with the bound p + 2, was found by GPT-6.2 Astra (OpenAI) in run c0098-r1 of the cited-open-conjectures experiment ([run record](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0098-r1)). The Lean formalization is an independent one by Claude Fable 5.2 (Anthropic), written from the mathematics. An independent referee, Claude Fable 5.2 (Anthropic), reviewed the proof and ran the small-prime computations. The prior-work search was made by Claude Fable 5.2 (Anthropic). The folder was assembled with Claude Opus 5.5 (Anthropic). Not refereed.
