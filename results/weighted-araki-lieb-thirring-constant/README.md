# Partly known: the weighted Araki–Lieb–Thirring constant for item 7 is G² (arXiv:2610.34388)

**A conjecture from an operator algebra paper.** Sami Abdullah Abed, Irina Nikolaeva and Andrej Novikov, *How characterisations of traces and central elements fail: sharp violation constants via michelson contrast and noncentrality*, [arXiv:2610.34388v1](https://arxiv.org/abs/2610.34388v1) (math.OA, October 25, 2026), Conjecture 11.1, the clause for item 7.

**Result.** For every n, every positive definite ρ ∈ M_n(ℂ) with largest and smallest eigenvalues a ≥ b > 0, and all positive semidefinite A, B ∈ M_n(ℂ),

Tr(ρ (B^{1/2}AB^{1/2})²) ≤ ((a + b)²/(4ab)) · Tr(ρ BA²B),  (a + b)²/(4ab) = G² = 1/(1 − δ²),  δ = (a − b)/(a + b).

So V_n ≤ G² − 1 for item 7. With the paper's Proposition 5.53, which proves V_n ≥ G² − 1, this gives V_n = G² − 1 for item 7, for every n ≥ 2 and every δ < 1: the item 7 clause of Conjecture 11.1. Lean checks the upper bound in full, and a 2 × 2 family, with the density fixed in advance, showing that no constant below G² works. The supremum V_n itself is not defined in Lean, and the passage of the lower bound from M₂ to M_n is the paper's. Singular ρ (δ = 1), where G² − 1 = ∞, is not covered.

**Partly known.** The inequality follows in two steps from a paper the source itself cites, J.-C. Bourin, *Symmetric norms and reverse inequalities to Davis and Hansen-Pedersen characterizations of operator convexity*, [arXiv:math/0511734](https://arxiv.org/abs/math/0511734) (November 30, 2005; Math. Inequal. Appl. 9(1) (2006) 33–42), the source's reference [29]:

- Corollary 1.6: "Let Z>0 with extremal eigenvalues a and b and let E be any projection. Then, EZE ≤ ((a+b)²/(4ab)) Z." Apply it on the Hilbert–Schmidt space (M_n with ⟨S, T⟩ = Tr(S*T)) to Z = left multiplication by ρ, which has the same extreme eigenvalues a and b, and to E the rank-one projection onto X = B^{1/2}AB^{1/2}, and evaluate both quadratic forms at Y = BA. This gives Tr(ρX²) · Tr(XY)²/Tr(X²)² ≤ ((a+b)²/(4ab)) · Tr(ρ BA²B).
- The classical inequality that Bourin quotes as his (1): "If A and B are such that the product AB is normal, then a classical inequality claims [1, p. 253] ‖AB‖ ≤ ‖BA‖" ([1] is Bhatia's *Matrix Analysis*). In the Frobenius norm with the factors B^{1/2}AB^{1/4} and B^{1/4}, whose product X is Hermitian, it is Tr(X²) ≤ Tr(XY). Together with the first step this is the inequality.

The source has both ingredients in some form: its Lemma 3.3 (page 9) is "For every projection p on H, pTp ≤ cosh² OLC(T) T", followed on page 10 by "For matrices it is also the case A = p of Bourin's inequality AZA ≤ ((a+b)²/(4ab))Z for 0 ≤ A ≤ 1 and Z > 0 with extremal eigenvalues a, b [29, Cor. 1.5]", and its Remark 5.26 (page 25) notes that the rank-one case of a different inequality, its (6), follows in M_n(ℂ) "from the Cauchy–Schwarz inequality ⟨Xy, y⟩² ≤ ⟨ρXy, Xy⟩⟨ρ⁻¹y, y⟩ and the Kantorovich inequality". It does not combine them for item 7, for which it proves only G² − 1 ≤ V_n ≤ κ − 1 and conjectures G² − 1. The two steps above are not a substitution into a stated theorem (the lift to the Hilbert–Schmidt space and the choice of X and Y are needed), so we label the result partly known rather than known. Our own proof, below, is a different short route (a commutator identity, a quadratic form in the weight, and the Kantorovich constant); no new technique is claimed. We found no record that states the inequality or closes the clause (see [Prior work](#prior-work-checked-december-10-2026)); no search proves novelty.

**Lean-validated.** The package compiles on GitHub Actions with only the three standard axioms, as one file in the repository's Lean sandbox (run 48656038243, and with the M₂ module of the item 12 section added, run 48827087426; see [Lean](#lean)). The package's own Lake build in `lean.yml` passed, before the M₂ module was added, on its branch (run 48656803265) and on main after the merge (run 48690578347); the Lake build with the M₂ module passed on its branch (run 48828239689). The folder also holds a [second result](#a-second-smaller-result-from-the-same-paper-item-12-at-p--½) from the same paper, on item 12, which proves the paper's conjectured value of that constant on M₂(ℂ).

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

## A second, smaller result from the same paper: item 12 at p = ½

**Result.** For every n, every positive definite ρ in M_n(ℂ) with κ = λ_max(ρ)/λ_min(ρ), and all positive semidefinite A, B, we prove in Lean 4 with Mathlib that

Tr(ρ(A + B)^{1/2}) ≤ ((κ + 1)/(2√κ)) · (Tr ρA^{1/2} + Tr ρB^{1/2}).

On matrix algebras at p = ½ this lowers the upper bound (1 + κ)/2 of Theorem 5.40(c) in arXiv:2610.34388v1 to the Kantorovich constant, a bound the paper does not state. It follows from the paper's Theorem 5.1 (Bourin's inequality) by the argument the paper uses for Theorem 5.4, so the method is not new.

**The conjecture on M₂(ℂ).** For p = ½ and every positive definite ρ ∈ M₂(ℂ) with κ = λ_max/λ_min, we prove in Lean 4 with Mathlib that c_{1/2}^T(ρ) = t_{1/2}(κ), the value conjectured on page 31 and in Section 11.2(4) of arXiv:2610.34388v1, where the paper proves t_{1/2}(κ) ≤ c ≤ (1 + κ)/2 and has only certified lower-bound numerics on M₂. Operator concavity of the square root reduces the upper bound to two rank-one summands, where Cayley–Hamilton turns it into a three-parameter real inequality that follows from the defining inequality of t_{1/2}; the lower bound is the paper's pair of rank-one projections. The proof is by Claude Opus 5.5, following a hand proof by Claude Fable 5.2; Lean accepts it with only the standard axioms, using this folder's definition of c_{1/2}^T, and we found no earlier record of the M₂ case in the sources we searched (the full texts of Tikhonov, Positivity 9 (2005), and Kosem, LAA (2006), were not read). The conjecture remains open for n ≥ 3, for other p and for other finite von Neumann algebras; the proof uses the closed form of 2 × 2 matrices and does not extend as it stands.

**The statement in the paper.**

- Page 10, Table 3, item 12: "φ((A + B)^{1/2}) ≤ φ(A^{1/2}) + φ(B^{1/2})", variables A, B, normalisation R, source "[80, Cor. 1]"; page 11: "Item 12 is the case f(t) = t^{1/2} of Tikhonov's characterisation by φ(f(A + B)) ≤ φ(f(A)) + φ(f(B)) for concave f with f(0) = 0 [80, Corollary 1]".
- Page 30, Section 5.10: "For 0 < p < 1 let c_p^T(ρ) = sup_{A,B∈M₊} φ((A + B)^p)/(φ(A^p) + φ(B^p)), and t_p(κ) = max_{0≤x≤1} 2^{p−1}(κx^p + (1 − x)^p)/(κx + 1 − x)." Theorem 5.40 (Items 12 and 34), (c): "t_p(κ_Z) ≤ c_p^T(ρ) ≤ (1 + κ_Z)/2, and t_p(κ) > 1 for κ > 1."
- Page 31, Remark 5.41: the upper bound (1 + κ_Z)/2 in (c) holds for every operator monotone f with f(0) = 0 in place of t^p. "Items 12 and 13. Item 12 is Theorem 5.40 with p = ½: t_{1/2}(κ_Z) ≤ c ≤ (1 + κ_Z)/2. … this supports the conjecture c_p^T = t_p(κ_Z) for p = ½." The table on page 5 lists items 12 and 34 as "in [t_p(κ_Z), (1 + κ_Z)/2] (Thm. 5.40)".
- Pages 58 and 59, Section 11.2, problem (4): "Subadditivity. Is c_p^T = t_p(κ_Z)? Numerically (not used in the proofs) no configuration exceeding t_p(κ_Z) was found in M₂(ℂ), M₃(ℂ) or M₂(ℂ) ⊕ M₂(ℂ) for p ∈ {0.1, 0.25, 0.5, 0.75}."
- Page 16, Theorem 5.1 (Item 1): sup |φ(X)|/φ(|X|) = G_Z, and "In M_n(ℂ) the supremum is G(ρ) = cosh OLC(ρ) = sec ψ(ρ) and is attained; for M_n(ℂ) cf. Bourin [29, Cor. 1.4, Rem. 1.9]". Page 18, Theorem 5.4 bounds φ(|A + B|) by writing |A + B| = U*A + U*B and applying Theorem 5.1 to each term.

So on M_n(ℂ), where κ_Z = κ, the paper proves t_{1/2}(κ) ≤ c_{1/2}^T(ρ) ≤ (1 + κ)/2, and this section proves c_{1/2}^T(ρ) ≤ (κ + 1)/(2√κ) = G(ρ), which is smaller for every κ > 1 (`kantorovich_le`).

**The proof.** Write S = A^{1/2}, T = B^{1/2}, X = (A + B)^{1/2}, so X² = S² + T², and m ≤ M for the extreme eigenvalues of ρ. Fix ε > 0, let L = S + T + ε (positive definite) and N = L⁻¹. Then Tr(SNS) ≤ Tr S, because S − SNS = SNT′NS + T′NSNT′ with T′ = T + ε; likewise Tr(TNT) ≤ Tr T. Completing a square, 0 ≤ Tr((ρ − √(mM) XN) L (ρ − √(mM) NX)) = Tr(ρLρ) − 2√(mM) Tr(ρX) + mM Tr(NX²), and Tr(NX²) = Tr(SNS) + Tr(TNT). The Kantorovich step (ρ − m)(M − ρ) ≥ 0 gives Tr(ρSρ) ≤ (m + M) Tr(ρS) − mM Tr S, and the same for T. Together, 2√(mM) Tr(ρX) ≤ (m + M)(Tr ρS + Tr ρT) + ε Tr(ρ²); let ε → 0. The shorter route through the paper's own tools: with contractions C₁, C₂ such that X = C₁*S + C₂*T, Theorem 5.1 gives φ(X) ≤ G(φ(|C₁*S|) + φ(|C₂*T|)) ≤ G(φ(S) + φ(T)), as in the proof of Theorem 5.4.

**Lean** (`WeightedALT/Subadditivity.lean`, namespace `WeightedALT.Subadditivity`). `subadd_sqrt` is the inequality with Mathlib's `CFC.sqrt` and a, b the greatest and least eigenvalue of ρ, κ = a/b, written (a/b + 1)/(2√(a/b)); `subadd_of_sq` is the same with the three square roots given as any positive semidefinite S, T, X with S² = A, T² = B, X² = A + B. `cT ρ` is the paper's c_{1/2}^T(ρ), defined as the supremum of `quotients ρ`, the quotients over positive semidefinite A, B with nonzero denominator; `cT_le` is c_{1/2}^T(ρ) ≤ (κ + 1)/(2√κ), and `bddAbove_quotients`, `one_le_cT` and `cT_bounds` show that this supremum is a genuine one, with 1 ≤ cT ρ ≤ (κ + 1)/(2√κ) for every positive definite ρ. `constant_one_fails` proves that with constant 1 the inequality fails at ρ = diag(9, 1) (Tr(ρX) = 160 > 116 = Tr(ρS) + Tr(ρT)), which is the paper's lower-bound configuration, and `one_lt_cT` turns any such configuration into 1 < cT ρ. `kantorovich_le` is (κ + 1)/(2√κ) ≤ (1 + κ)/2 for κ ≥ 1, `spectrum_eq_range` identifies the eigenvalue range with `spectrum ℝ ρ`, and `trace_mul_im_eq_zero` shows that the traces compared are real. The audit lines are in [Lean](#lean).

**Lean on M₂** (`WeightedALT/SubadditivityM2.lean`, namespace `WeightedALT.SubadditivityM2`). `cT_eq_t` is c_{1/2}^T(ρ) = t_{1/2}(a/b) for every positive definite ρ ∈ M₂(ℂ) with a, b its greatest and least eigenvalue, where c_{1/2}^T is `Subadditivity.cT`, the definition above, imported rather than restated. `tp p κ` is the paper's t_p(κ) = max_{0≤x≤1} 2^{p−1}(κx^p + (1 − x)^p)/(κx + 1 − x), written for general p as the supremum over [0, 1] (`Real.rpow` for x^p) and used at p = ½; the function is continuous on [0, 1], so the supremum is the paper's maximum (not needed for the statement). `cT_le_t` and `t_le_cT` are the two halves. `main_ineq` is the matrix inequality: if the eigenvalues of ρ lie in [m, M] and c ≥ 1 satisfies the symmetric-pair inequality (S) with κ = M/m (`SymmBound`), then Tr(ρX) ≤ c Tr(ρ(S + T)) for all positive semidefinite S, T, X ∈ M₂(ℂ) with X² = S² + T²; `bound_t` and `symmBound_of_bound` show that c = t_{1/2}(κ) qualifies. `rank_one` is its case det S = det T = 0, `key2` the 2 × 2 lemma that turns a bound on the trace and discriminant of a Hermitian Z into Tr(ρZ) ≥ 0, and `real_main` the real inequality of the rank-one case in the variables Tr S, Tr T, Tr X, det X and det(S + T), which `core_norm` proves in the normalised form Tr S + Tr T = 2 with three free parameters. Operator concavity of the square root is Mathlib's `CFC.concaveOn_sqrt`, used through Mathlib's L2 operator norm on matrices; the square root and the Loewner order do not depend on the norm. Two long proofs (`rank_one`, `main_ineq`) raise `maxHeartbeats` to 1,000,000.

**Prior work.** The paper states only (1 + κ_Z)/2 for this constant (Theorem 5.40(c), Remark 5.41, pages 31, 58 and 59). A pattern search of December 10, 2026 through Bourin's papers (arXiv:math/0511734, arXiv:math/0601543) and the subadditivity literature around them found no statement of this bound. The nearest item, the inequality |A₁ + ⋯ + A_m| ≤ ((ω + 1)/(2√ω))(|A₁| + ⋯ + |A_m|) for invertible summands of condition number at most ω, quoted from Lee and from Zhang in the Bourin–Zhang survey [arXiv:2610.30538](https://arxiv.org/abs/2610.30538), has the same constant but no weight ρ and no square root of a sum. Tikhonov's paper [80] (Positivity 9 (2005)), the source of item 12, was not opened. No search proves novelty.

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
| `Subadditivity.lean` | `subadd_sqrt`, `subadd_of_sq`, `cT_le` | item 12 at p = ½: Tr(ρ(A + B)^{1/2}) ≤ ((κ + 1)/(2√κ))(Tr ρA^{1/2} + Tr ρB^{1/2}), and c_{1/2}^T(ρ) ≤ (κ + 1)/(2√κ) (see the section on item 12) |
| | `core` | the same for Hermitian ρ with (ρ − m)(M − ρ) ≥ 0, positive semidefinite S, T and Hermitian X with X² = S² + T² |
| | `quotient_le`, `bddAbove_quotients`, `one_le_cT`, `cT_bounds`, `mem_quotients_of_sq`, `one_lt_cT` | the supremum c_{1/2}^T(ρ) is a genuine supremum, 1 ≤ c_{1/2}^T(ρ) ≤ (κ + 1)/(2√κ) |
| | `constant_one_fails` | the constant 1 fails at ρ = diag(9, 1) |
| | `kantorovich_le`, `const_symm`, `spectrum_eq_range`, `trace_mul_im_eq_zero` | (κ + 1)/(2√κ) ≤ (1 + κ)/2; the constant is unchanged under κ ↦ 1/κ; the eigenvalue range is the real spectrum; the traces are real |
| `SubadditivityM2.lean` | `cT_eq_t` | the conjecture for p = ½ on M₂(ℂ): c_{1/2}^T(ρ) = t_{1/2}(κ) for every positive definite ρ ∈ M₂(ℂ), with `Subadditivity.cT` |
| | `cT_le_t`, `t_le_cT` | the upper bound (new) and the lower bound (the paper's Theorem 5.40(c), from its pair of rank-one projections) |
| | `main_ineq`, `rank_one` | Tr(ρX) ≤ c Tr(ρ(S + T)) on M₂ for positive semidefinite S, T, X with X² = S² + T², the eigenvalues of ρ in [m, M], and any c ≥ 1 satisfying (S) with κ = M/m; the rank-one case |
| | `key2`, `real_main`, `bound_t` | the 2 × 2 lemma, the real inequality of the rank-one case, and t_{1/2}(κ) ≥ 1 with its defining inequality |

`sharp` is stated with C, not B; with B = C², `sqrt_eq_of_sq` gives B^{1/2} = C, so it says that `weighted_ALT` fails on M₂ for every constant below G². The eigenvalues of the density are given by the two eigenvector equations; Lean does not state `IsGreatest` and `IsLeast` for them.

**Audit.** `WeightedALT/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide`. Its output on GitHub Actions (December 11, 2026), compiling the five modules `Main`, `Sharp`, `Subadditivity`, `SubadditivityM2` and `Audit` concatenated in import order as one file, each in its own section, in the repository's Lean sandbox (Lean and Mathlib v4.36.0, run 48827087426, exit 0):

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
WeightedALT.Subadditivity.core depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.subadd_of_sq depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.subadd_sqrt depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.quotient_le depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.bddAbove_quotients depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.cT_le depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.one_le_cT depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.trace_mul_im_eq_zero depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.constant_one_fails depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.spectrum_eq_range depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.exists_extremes depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.cT_bounds depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.mem_quotients_of_sq depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.one_lt_cT depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.kantorovich_le depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.Subadditivity.const_symm depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.SubadditivityM2.real_main depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.SubadditivityM2.key2 depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.SubadditivityM2.rank_one depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.SubadditivityM2.main_ineq depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.SubadditivityM2.bound_t depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.SubadditivityM2.cT_le_t depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.SubadditivityM2.t_le_cT depends on: [propext, Classical.choice, Quot.sound]
WeightedALT.SubadditivityM2.cT_eq_t depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The first 37 lines are those of the four-module file of December 10 (run 48656038243). The package's own Lake build in `lean.yml` passed, before `SubadditivityM2` was added, on its branch (run 48656803265) and on main after the merge (run 48690578347), with those 37 lines; the Lake build with `SubadditivityM2` passed on its branch (run 48828239689), with the eight new audit lines on the same three axioms.

**Planted defects.** Three altered copies were compiled in the same sandbox, and all three failed, as they should. A failing proof shows only that the proof depends on the change; that each altered statement is false comes from the reason given.

- **Item 7.** The file of the first three modules (`Main`, `Sharp`, `Audit`, before `Subadditivity` was added; unaltered, it passed in run 48652432729 with the same first 21 audit lines as above) with the constant of `core` lowered from (a + b)² to (a + b)² − (a − b)²/1000, in its statement and in its step `key`, was compiled in the same sandbox and failed, as it should (run 48652439703, exit 1). Lean rejects the step `key` of `core` ("linarith failed to find a contradiction") and, incidentally, the last step of `weighted_ALT_of_sq`, and the audit then reports `sorryAx` for `core`, `weighted_ALT_of_sq`, `weighted_ALT`, `violation_le` and `weighted_ALT_spectrum`; the other sixteen audited theorems keep the three standard axioms. The altered statement is false for a > b by `sharp_loewner`.
- **Item 12.** The four-module file with the constant of `Subadditivity.core` halved, from (m + M)/(2√(mM)) to (m + M)/(4√(mM)), in its statement and in its last step, failed (run 48656043317, exit 1). Lean rejects the last step of `Subadditivity.core` ("linarith failed to find a contradiction") and, incidentally, `subadd_of_sq` (a type mismatch with the altered constant), and the audit reports `sorryAx` for `core`, `subadd_of_sq`, `subadd_sqrt`, `quotient_le`, `bddAbove_quotients`, `cT_le`, `one_le_cT`, `cT_bounds` and `one_lt_cT` in `Subadditivity`; the 28 other audited theorems keep the three standard axioms. The altered statement is false: m = M = 1, ρ = S = X = 1 and T = 0 give n ≤ n/2.
- **Item 12 on M₂.** The five-module file with the constant κ + 1 lowered to κ + 99/100 on the right-hand side of the symmetric-pair inequality (S), the hypothesis `SymmBound` that the M₂ proof derives from the definition of t_{1/2}, everything else unchanged, failed (run 48827089858, exit 1). Lean rejects `symmBound_of_bound` (a type mismatch: the inequality proved from the definition of t_{1/2} has κ + 1), the step of `case_large` that combines (S) at the effective angle with the bound g ≥ u·V_e ("linarith failed to find a contradiction"), and a rewrite in `core_norm` that no longer matches; the audit reports `sorryAx` for `real_main`, `rank_one`, `main_ineq`, `cT_le_t`, `t_le_cT` and `cT_eq_t` in `SubadditivityM2`, and the other 39 audited theorems, the 37 earlier ones with `key2` and `bound_t`, keep the three standard axioms. The altered (S) is false: with c = t_{1/2}(κ) and κ > 1, (S) holds with equality at the angle where x attains the maximum in the definition of t_{1/2}, and lowering the right-hand side breaks it there.

## Numerical checks

Double-precision checks on GitHub Actions, supporting evidence and not part of the proof; their scripts are not in the repository. On 12,000 random tuples (n = 2 to 5, condition numbers up to about 148, B full rank, singular and nearly singular), the largest value of L/(G²R) was 0.999980 and the largest relative residual of the identity of step 3 was 7.0 × 10⁻¹⁵ (run 48643317500). An independent check by the referee, on 20,000 random tuples and on the paper's family in M₂ and M₃, found no value of L/(G²R) above 1, and the family approaching 1 from below (run 48647855270).

## What is not claimed

- **Not the supremum in Lean.** V_n is not defined in Lean. The equality V_n = G² − 1 combines the Lean upper bound with the paper's Proposition 5.53, whose passage from M₂ to M_n (Theorem 4.15 and Remark 4.16) is not formalised. Lean's sharpness theorem is on M₂.
- **Not δ = 1.** Singular densities are excluded, as in the paper ("unless stated otherwise ρ > 0, i.e. δ < 1", page 8); there G² − 1 = ∞.
- **Not finite von Neumann algebras.** Only M_n(ℂ) is treated. The steps above use only a positive trace and the bounds b ≤ ρ ≤ a, so they may carry over to a finite von Neumann algebra with a faithful tracial state and the constant G(ρ)², but this was not checked, by hand or in Lean. Whether c_{2,1} = G_Z² with the central constant G_Z (problem (6), page 59) was not examined.
- **Not the other clauses** of Conjecture 11.1 (items 6, 8, 9 and 25).
- **Not c_{1/2}^T = t_{1/2}(κ) beyond M₂(ℂ).** The item 12 conjecture is proved only for p = ½ on M₂(ℂ); n ≥ 3, other p and other finite von Neumann algebras are open.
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

The question, the lower bound and the family that approaches it are due to Sami Abdullah Abed, Irina Nikolaeva and Andrej Novikov. The two inequalities from which the result follows quickly are Jean-Christophe Bourin's Corollary 1.6 and the classical inequality he quotes. The proof and its Lean formalisation were written by Claude Fable 5.2 (Anthropic). An independent referee, Claude Fable 5.2 (Anthropic), reviewed the formal statement against the rendered pages, rechecked the result numerically, and wrote the fixed-density sharpness theorem (`sharp`, `sharp_pq`, `ρ0_eig_top`, `ρ0_eig_bot`) and the restatements `weighted_ALT_spectrum`, `sqrt_eq_of_sq`, `extremes_exist` and `sides_real`. The prior-work search, which found the route through Bourin, was made by Claude Fable 5.2 (Anthropic). For the second result (item 12), the proof and its Lean formalisation were written by Claude Fable 5.2 (Anthropic), and an independent referee, Claude Fable 5.2 (Anthropic), reviewed it and wrote `spectrum_eq_range`, `exists_extremes`, `cT_bounds`, `mem_quotients_of_sq`, `one_lt_cT`, `kantorovich_le` and `const_symm`. For the M₂ case of the item 12 conjecture, the hand proof is by Claude Fable 5.2 (Anthropic), and the proof as formalised and its Lean formalisation are by Claude Opus 5.5 (Anthropic); independent statement review and prior-work search by Claude Opus 5.5 (Anthropic), December 11, 2026. The folder was assembled with Claude Opus 5.5 (Anthropic). Not refereed.
