# Partly known: the weighted Araki–Lieb–Thirring constant for item 7 is G² (arXiv:2610.34388)

**A conjecture from an operator algebra paper.** Sami Abdullah Abed, Irina Nikolaeva and Andrej Novikov, *How characterisations of traces and central elements fail: sharp violation constants via michelson contrast and noncentrality*, [arXiv:2610.34388v1](https://arxiv.org/abs/2610.34388v1) (math.OA, October 25, 2026), Conjecture 11.1, the clause for item 7.

**Result.** For every n, every positive definite ρ ∈ M_n(ℂ) with largest and smallest eigenvalues a ≥ b > 0, and all positive semidefinite A, B ∈ M_n(ℂ),

Tr(ρ (B^{1/2}AB^{1/2})²) ≤ ((a + b)²/(4ab)) · Tr(ρ BA²B),  (a + b)²/(4ab) = G² = 1/(1 − δ²),  δ = (a − b)/(a + b).

So V_n ≤ G² − 1 for item 7. With the paper's Proposition 5.53, which proves V_n ≥ G² − 1, this gives V_n = G² − 1 for item 7, for every n ≥ 2 and every δ < 1: the item 7 clause of Conjecture 11.1. Lean checks the upper bound in full, and a 2 × 2 family, with the density fixed in advance, showing that no constant below G² works. The supremum V_n itself is not defined in Lean, and the passage of the lower bound from M₂ to M_n is the paper's. Singular ρ (δ = 1), where G² − 1 = ∞, is not covered.

**Partly known.** The inequality follows in two steps from a paper the source itself cites, J.-C. Bourin, *Symmetric norms and reverse inequalities to Davis and Hansen-Pedersen characterizations of operator convexity*, [arXiv:math/0511734](https://arxiv.org/abs/math/0511734) (November 30, 2005; Math. Inequal. Appl. 9(1) (2006) 33–42), the source's reference [29]:

- Corollary 1.6: "Let Z>0 with extremal eigenvalues a and b and let E be any projection. Then, EZE ≤ ((a+b)²/(4ab)) Z." Apply it on the Hilbert–Schmidt space (M_n with ⟨S, T⟩ = Tr(S*T)) to Z = left multiplication by ρ, which has the same extreme eigenvalues a and b, and to E the rank-one projection onto X = B^{1/2}AB^{1/2}, and evaluate both quadratic forms at Y = BA. This gives Tr(ρX²) · Tr(XY)²/Tr(X²)² ≤ ((a+b)²/(4ab)) · Tr(ρ BA²B).
- The classical inequality that Bourin quotes as his (1): "If A and B are such that the product AB is normal, then a classical inequality claims [1, p. 253] ‖AB‖ ≤ ‖BA‖" ([1] is Bhatia's *Matrix Analysis*). In the Frobenius norm with the factors B^{1/2}AB^{1/4} and B^{1/4}, whose product X is Hermitian, it is Tr(X²) ≤ Tr(XY). Together with the first step this is the inequality.

The source has both ingredients in some form: its Lemma 3.3 (page 9) is "For every projection p on H, pTp ≤ cosh² OLC(T) T", followed on page 10 by "For matrices it is also the case A = p of Bourin's inequality AZA ≤ ((a+b)²/(4ab))Z for 0 ≤ A ≤ 1 and Z > 0 with extremal eigenvalues a, b [29, Cor. 1.5]", and its Remark 5.26 (page 25) notes that the rank-one case of a different inequality, its (6), follows in M_n(ℂ) "from the Cauchy–Schwarz inequality ⟨Xy, y⟩² ≤ ⟨ρXy, Xy⟩⟨ρ⁻¹y, y⟩ and the Kantorovich inequality". It does not combine them for item 7, for which it proves only G² − 1 ≤ V_n ≤ κ − 1 and conjectures G² − 1. The two steps above are not a substitution into a stated theorem (the lift to the Hilbert–Schmidt space and the choice of X and Y are needed), so we label the result partly known rather than known. Our own proof, below, is a different short route (a commutator identity, a quadratic form in the weight, and the Kantorovich constant); no new technique is claimed. We found no record that states the inequality or closes the clause (see [Prior work](#prior-work-checked-december-10-2026)); no search proves novelty.

**Lean-validated.** The package compiles on GitHub Actions with only the three standard axioms, as one file in the repository's Lean sandbox (run 48652432729; see [Lean](#lean)). The package's own Lake build in `lean.yml` will run on this branch.

**In plain words.** A positive functional φ on matrices is a trace exactly when it satisfies certain inequalities; item 7 is the Araki–Lieb–Thirring inequality φ((B^{1/2}AB^{1/2})²) ≤ φ(BA²B). For φ = Tr(ρ ·) with a density ρ that is not a multiple of the identity, the inequality can fail, and the paper asks by how much: what is the best constant c with φ((B^{1/2}AB^{1/2})²) ≤ c · φ(BA²B), as a function of how far ρ is from the identity. The paper shows that c is at least G² = (a + b)²/(4ab), the square of the Kantorovich constant of ρ, and at most the condition number a/b, and conjectures G². This folder proves that G² is enough, so the conjecture holds for item 7. The argument is short and close to known inequalities, which is why the folder is labelled partly known.

## The statement

Read from the rendered pages of arXiv:2610.34388v1.

- Page 2, the scale: "δ = OMC(ρ) = (λ_max(ρ) − λ_min(ρ))/(λ_max(ρ) + λ_min(ρ)) = (κ(ρ) − 1)/(κ(ρ) + 1) ∈ [0, 1]", and the Kantorovich constant "G = G(ρ) = cosh OLC(ρ) = (1 + κ(ρ))/(2√κ(ρ)) = 1/√(1 − δ²) = sec ψ".
- Page 2, the envelope: for an inequality L ≤ R, "On M_n we also fix a normalisation N > 0 that makes the quotient (L − R)/N invariant under the scaling of ρ and of the variables (mostly N = R, and then (L − R)/N = L/R − 1), and call V_n(δ) = sup{(L − R)/N : ρ ≥ 0 in M_n, OMC(ρ) = δ, all operator variables free}".
- Page 8: "On M_n = M_n(ℂ) we use the usual trace Tr in place of τ", φ = φ_ρ = Tr(ρ ·), "We write a ≥ b for the extreme eigenvalues of ρ", and "unless stated otherwise ρ > 0, i.e. δ < 1. Variables called P, Q, R are orthogonal projections, A, B ≥ 0 unless said otherwise".
- Page 10, Table 3, item 7: "φ((B^{1/2}AB^{1/2})²) ≤ φ(BA²B)", variables A, B, normalisation N = R, source "[14, Lemma 2]; item 38 with (r, q) = (2, 1)". Page 11: "Item 7 is the Araki–Lieb–Thirring inequality φ((B^{1/2}AB^{1/2})^{rq}) ≤ φ((B^{r/2}A^rB^{r/2})^q) (item 38) with r = 2 and outer exponent 1 [14, Lemma 2]".
- Page 16: the suprema of Section 5 "are over tuples for which the denominator is nonzero", and on M_n, "a ≥ b > 0 are the extreme eigenvalues of ρ and κ = a/b = (1 + δ)/(1 − δ), G = (a + b)/(2√(ab)) = 1/√(1 − δ²)".
- Page 36, Proposition 5.53 (Item 7): "G_Z(ρ)² ≤ c_{2,1}(ρ) ≤ κ_Z(ρ) in every finite von Neumann algebra. In M_n(ℂ), G² − 1 ≤ V_n ≤ κ − 1 for item 7, and the value G² of the quotient is approached by the explicit family in the proof." After the proof: "On M_n we conjecture that G² is the constant (Conjecture 11.1)."
- Page 57, Conjecture 11.1: "V_n = G² − 1 for item 7 and V_n = g₂₅(δ) for item 25 in every dimension; …". Only the item 7 clause is treated here.
- Page 59, open problem (6): "For the Araki–Lieb–Thirring inequality of [14] (exponents r > 1 and q > 0, all A, B ≥ 0), 1 < c_{r,q} ≤ κ_Z and sup_q c_{r,q} = κ_Z (Proposition 5.51); find c_{r,q}; for (r, q) = (2, 1), G_Z² ≤ c_{2,1} ≤ κ_Z (Proposition 5.53)."

With N = R the quotient is L/R − 1, so for item 7 the clause says: the supremum of Tr(ρ(B^{1/2}AB^{1/2})²)/Tr(ρBA²B) over positive semidefinite A, B with nonzero denominator and over densities of contrast δ is G². On M_n the upper bound above gives c_{2,1}(ρ) ≤ G(ρ)² for each positive definite ρ, and Proposition 5.53 gives the reverse, so c_{2,1}(ρ) = G(ρ)² on M_n. Problem (6) asks for c_{2,1} in every finite von Neumann algebra, with the central constant G_Z; that is not settled here.

## The proof

Write C = B^{1/2} (positive semidefinite, C² = B), X = CAC (Hermitian) and Y = BA = C²A, so Y* = AC², L = Tr(ρX²) and R = Tr(ρYY*) = Tr(ρBA²B). Only "A Hermitian" and "C positive semidefinite" are used; B may be singular.

**1. The unweighted step.** With M = CA − AC, expanding and using the cyclicity of the trace,

Tr(YX) + Tr(XY*) − 2 Tr(X²) = Tr(C · MCM*) ≥ 0,

because C and MCM* are positive semidefinite. Call this number F₃.

**2. A quadratic form in the weight.** For a positive semidefinite N and real c, d,

0 ≤ Tr(N (cY − dX)(cY − dX)*) = c² Tr(NYY*) − cd (Tr(NYX) + Tr(NXY*)) + d² Tr(NX²).

**3. The bounds b ≤ ρ ≤ a.** Take N = ρ − b with (c, d) = (a + b, 2b), and N = a − ρ with (c, d) = (a + b, 2a); call the two nonnegative numbers F₁ and F₂. A direct expansion gives

(a − b) · ((a + b)² R − 4ab L) = a F₁ + b F₂ + 2ab(a + b)(a − b) F₃.

If a > b this is 4ab L ≤ (a + b)² R. If a = b, then ρ = b, and L = b Tr(X²) ≤ b Tr(YY*) = R since Tr(YY*) − Tr(X²) = Tr((Y − X)(Y − X)*) + F₃.

Read with inverses, the same argument is: Tr(X²) ≤ Tr(YX) (step 1), Tr(YX)² ≤ Tr(ρYY*) Tr(ρ⁻¹X²) (Cauchy–Schwarz), and Tr(ρX²) Tr(ρ⁻¹X²) ≤ G² Tr(X²)² (Kantorovich's inequality for the positive operator X²).

**Sharpness (the paper's).** The proof of Proposition 5.53 takes, in the eigenbasis f₁, f₂ of ρ in M₂, B = ηf₁f₁* + f₂f₂* and A = uu* with u = f₁ + sηf₂, and lets η → 0. Lean checks an equivalent family: ρ = [[p, q], [q, p]] with p = (a + b)/2 and q = (a − b)/2, C = diag(t, 1) and A = uuᵀ with u = (p, −qt²). On it Tr(ρ(CAC)²) = t⁴p(p² + q²t²)(p² − 2q²t + q²t²) and Tr(ρC²A·AC²) = t⁴p(p² + q²t⁴)(p² − q²), whose quotient tends to p²/(p² − q²) = G² as t → 0.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full** for the upper bound, stated as in the paper, and it proves the sharpness of the constant on M₂ with a fixed density. It does not define the supremum V_n, and it does not pass the lower bound from M₂ to M_n.

**The formal statement** (`WeightedALT/Main.lean`):

```lean
theorem weighted_ALT {ρ A B : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    (ρ * (CFC.sqrt B * A * CFC.sqrt B) ^ 2).trace.re
      ≤ (a + b) ^ 2 / (4 * a * b) * (ρ * (B * A ^ 2 * B)).trace.re
```

- M_n(ℂ) is `Matrix n n ℂ` for an arbitrary finite index type `n`, so every n ≥ 1 is covered, more than the paper's n ≥ 2. ρ > 0 is `ρ.PosDef`, which is δ < 1. A, B ≥ 0 is `PosSemidef`.
- a and b are the greatest and least of Mathlib's eigenvalues of the Hermitian matrix ρ. `weighted_ALT_spectrum` states the same inequality with a and b the greatest and least points of `spectrum ℝ ρ` instead, with no reference to Mathlib's eigenvalue function, and `extremes_exist` shows that such a and b exist for every positive definite ρ, so the hypotheses are not vacuous.
- B^{1/2} is Mathlib's `CFC.sqrt B` in the Loewner order (`order_is_loewner`); `sqrt_eq_of_sq` proves that it equals every positive semidefinite S with S * S = B, and `weighted_ALT_of_sq` states the inequality with such an S.
- φ = Tr(ρ ·) is `(ρ * ·).trace`, a complex number, and the inequality is between real parts. `trace_left_nonneg`, `trace_right_nonneg` and `sides_real` show that both traces are nonnegative reals, so nothing is lost.
- The constant is written (a + b)²/(4ab); `kantorovich_eq` proves that it equals the paper's 1/(1 − δ²) with δ = (a − b)/(a + b). The inequality is in product form L ≤ G²R, which needs no assumption R ≠ 0; `violation_le` is the paper's quotient L/R − 1 ≤ G² − 1 when R ≠ 0.

**The theorems.**

| File | Theorem | What it proves |
|---|---|---|
| `Main.lean` | `commutator_step` | step 1: Tr(YX) + Tr(XY*) − 2 Tr(X²) ≥ 0 |
| | `quad_form` | step 2, for a positive semidefinite weight N |
| | `core` | step 3: b ≤ ρ ≤ a in the Loewner order, A Hermitian and C ≥ 0 give 4ab Tr(ρ(CAC)²) ≤ (a + b)² Tr(ρC²A·AC²) |
| | `loewner_lower`, `loewner_upper` | eigenvalues in [b, a] give ρ − b ≥ 0 and a − ρ ≥ 0 |
| | `weighted_ALT_of_sq`, `weighted_ALT` | the inequality, with any positive semidefinite square root of B or with `CFC.sqrt B` |
| | `weighted_ALT_spectrum` | the same with a, b the extreme points of `spectrum ℝ ρ`, in product form |
| | `violation_le` | L/R − 1 ≤ G² − 1 when R ≠ 0 |
| | `trace_left_nonneg`, `trace_right_nonneg`, `sides_real` | both sides are nonnegative reals |
| | `kantorovich_eq` | (a + b)²/(4ab) = 1/(1 − δ²) |
| | `order_is_loewner`, `sqrt_eq_of_sq`, `extremes_exist` | the reading of `CFC.sqrt` and of the hypotheses |
| `Sharp.lean` | `sharp` | for 0 < b ≤ a and every c < (a + b)²/(4ab), the density ρ0((a + b)/2, (a − b)/2) has positive semidefinite A, C ∈ M₂(ℂ) with c · Tr(ρC²A·AC²) < Tr(ρ(CAC)²) |
| | `ρ0_eig_top`, `ρ0_eig_bot` | ρ0(p, q) = [[p, q], [q, p]] has eigenvectors (1, 1) for p + q and (1, −1) for p − q, so ρ0((a + b)/2, (a − b)/2) has eigenvalues a and b |
| | `sharp_pq` | the same as `sharp` for ρ0(p, q) and every c with c(p² − q²) < p² |
| | `sharp_loewner` | the same with ρ constrained only by b ≤ ρ ≤ a (the hypotheses of `core`), ρ depending on c |

`sharp` is stated with C, not B; with B = C², `sqrt_eq_of_sq` gives B^{1/2} = C, so it says that `weighted_ALT` fails on M₂ for every constant below G². The eigenvalues of the density are given by the two eigenvector equations; Lean does not state `IsGreatest` and `IsLeast` for them.

**Audit.** `WeightedALT/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide`. Its output on GitHub Actions (December 10, 2026), compiling the three modules `Main`, `Sharp` and `Audit` concatenated in import order as one file, each in its own section, in the repository's Lean sandbox (Lean and Mathlib v4.36.0, run 48652432729, exit 0):

```
WeightedALT.commutator_step depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.quad_form depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.core depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.loewner_lower depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.loewner_upper depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.weighted_ALT_of_sq depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.weighted_ALT depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.trace_left_nonneg depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.trace_right_nonneg depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.violation_le depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.kantorovich_eq depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.order_is_loewner depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.sqrt_eq_of_sq depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.extremes_exist depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.weighted_ALT_spectrum depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.sides_real depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.sharp_loewner depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.ρ0_eig_top depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.ρ0_eig_bot depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.sharp_pq depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.sharp depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The package's own Lake build in `lean.yml` will run on this branch; until it has passed, the single-file check above is the Lean record.

**Planted defect.** The same file with the constant of `core` lowered from (a + b)² to (a + b)² − (a − b)²/1000, in its statement and in its step `key`, was compiled in the same sandbox and failed, as it should (run 48652439703, exit 1). Lean rejects the step `key` of `core` ("linarith failed to find a contradiction") and, incidentally, the last step of `weighted_ALT_of_sq`, and the audit then reports `sorryAx` for `core`, `weighted_ALT_of_sq`, `weighted_ALT`, `violation_le` and `weighted_ALT_spectrum`; the other sixteen audited theorems keep the three standard axioms. A failing proof shows only that the proof depends on the change; the altered statement is false for a > b by `sharp_loewner`.

## Numerical checks

Double-precision checks on GitHub Actions, supporting evidence and not part of the proof; their scripts are not in the repository. On 12,000 random tuples (n = 2 to 5, condition numbers up to about 148, B full rank, singular and nearly singular), the largest value of L/(G²R) was 0.999980 and the largest relative residual of the identity of step 3 was 7.0 × 10⁻¹⁵ (run 48643317500). An independent check by the referee, on 20,000 random tuples and on the paper's family in M₂ and M₃, found no value of L/(G²R) above 1, and the family approaching 1 from below (run 48647855270).

## What is not claimed

- **Not the supremum in Lean.** V_n is not defined in Lean. The equality V_n = G² − 1 combines the Lean upper bound with the paper's Proposition 5.53, whose passage from M₂ to M_n (Theorem 4.15 and Remark 4.16) is not formalised. Lean's sharpness theorem is on M₂.
- **Not δ = 1.** Singular densities are excluded, as in the paper ("unless stated otherwise ρ > 0, i.e. δ < 1", page 8); there G² − 1 = ∞.
- **Not finite von Neumann algebras.** Only M_n(ℂ) is treated. The steps above use only a positive trace and the bounds b ≤ ρ ≤ a, so they may carry over to a finite von Neumann algebra with a faithful tracial state and the constant G(ρ)², but this was not checked, by hand or in Lean. Whether c_{2,1} = G_Z² with the central constant G_Z (problem (6), page 59) was not examined.
- **Not the other clauses** of Conjecture 11.1 (items 6, 8, 9 and 25).
- **Not a new technique.** See Partly known above.
- **Not refereed.** The proof was checked by one independent referee and by Lean, not by peer review.

## Prior work checked (December 10, 2026)

No record was found that states Tr(ρ(B^{1/2}AB^{1/2})²) ≤ ((a + b)²/(4ab)) Tr(ρBA²B) or proves the item 7 clause. The closest prior work is Bourin's, credited at the top. No search proves novelty.

- **The source's references.** Bourin [29] (arXiv:math/0511734) was read in full: none of its statements is a trace inequality with a weight ρ on products of A and B, and none states the target; it implies it only through the two steps above. Bourin's survey *Matrix versions of some classical inequalities* ([arXiv:math/0601543](https://arxiv.org/abs/math/0601543)) was read as well; its closest items (Theorems 1.2, 2.1 and 3.2) put the matrix with extreme eigenvalues a, b inside a product compared in a symmetric norm.
- **Other literature.** Audenaert, *On the Araki–Lieb–Thirring inequality* ([arXiv:math/0701129](https://arxiv.org/abs/math/0701129)), and Liu and Cheng, *On Araki-type trace inequalities* ([arXiv:2507.05242](https://arxiv.org/abs/2507.05242)), have no weight independent of A and B. The 26 works that OpenAlex lists as citing Bikchentaev's characterisation (Lobachevskii J. Math. 32 (2011), the source's [14]) were read by title, and OpenAlex keyword searches combining Araki–Lieb–Thirring with Kantorovich or positive functionals were read by title: none bounds the weighted inequality. Not read: the monographs on the Mond–Pečarić method, Hiai–Petz and Zhan, where a weighted statement cannot be excluded. Semantic Scholar refused the requests (HTTP 429).
- **The source and its authors.** arXiv:2610.34388 has one version (v1). OpenAlex lists no citing work. The authors' later preprint [arXiv:2611.21667v1](https://arxiv.org/abs/2611.21667v1) (Novikov and Nikolaeva, November 11, 2026) does not treat item 7; its scope note mentions later three-author manuscripts on sharp weighted trace inequalities that it does not reproduce, so an unposted manuscript of the authors that proves this bound cannot be excluded.
- **AI-result records.** GitHub code and issue searches for the arXiv identifier and for the inequality's names: the-omega-institute/trureturing has issues or pull requests on items 6, 8 and 9 and §11.2(5) of the source, not item 7; Javiops/open-lemma lists the item 7 clause as open; nothing in 1337isnot1337/solved-conjectures, lefttosolve2/open-math-agents, beatarxiv/beatarxiv or the-omega-institute/mathesis-catalog, or among the repository names of the lean4human organisation, where three repositories treat other parts of the source. lefttosolve.com has no page for the source. A Zenodo note by Haobo Ma ([doi:10.5281/zenodo.24407265](https://doi.org/10.5281/zenodo.24407265), November 20, 2026) extends §11.2(5) of the source and does not mention item 7. DataCite searches of recent records on Araki–Lieb–Thirring, Kantorovich and Michelson contrast found nothing on this inequality.
- **MathOverflow and Mathematics Stack Exchange.** Searches for Araki–Lieb–Thirring, Kantorovich and trace inequalities found only unweighted questions.

## Credit

The question, the lower bound and the family that approaches it are due to Sami Abdullah Abed, Irina Nikolaeva and Andrej Novikov. The two inequalities from which the result follows quickly are Jean-Christophe Bourin's Corollary 1.6 and the classical inequality he quotes. The proof and its Lean formalisation were written by Claude Fable 5.2 (Anthropic). An independent referee, Claude Fable 5.2 (Anthropic), reviewed the formal statement against the rendered pages, rechecked the result numerically, and wrote the fixed-density sharpness theorem (`sharp`, `sharp_pq`, `ρ0_eig_top`, `ρ0_eig_bot`) and the restatements `weighted_ALT_spectrum`, `sqrt_eq_of_sq`, `extremes_exist` and `sides_real`. The prior-work search, which found the route through Bourin, was made by Claude Fable 5.2 (Anthropic). The folder was assembled with Claude Opus 5.5 (Anthropic). Not refereed.
