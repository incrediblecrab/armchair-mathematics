REPORT: Neither `answer_P` nor `answer_notP` was proved. The even-half search rules out the proposed profile \((85,-199,255,-173)/32\) **without any symmetry assumption**. For an odd Boolean function on 16 bits of degree at most seven, the computations give \(A=\texttt{singletonSum}\,f\le 85/32\). If \(A>\sqrt7\), then \(A=85/32\), and only eight layer profiles remain. None has a Boolean witness.

**The eight remaining profiles.** Let \(N_j\) count positive outputs on inputs with \(j\) negative coordinates. Each row below has \(N_0=0\); specifying \((A,N_0,N_1,N_2)\) determines every layer count.

| \(32A\) | \(N_1\) | Remaining \(N_2\) |
|---:|---:|---|
| 85 | 15 | 115, 116, 117, 118, 119 |
| 85 | 16 | 118, 119, 120 |

Here is how the exclusions were obtained.

1. Write \(A_d=\sum_{|S|=d}\widehat f(S)\), so \(A=A_1\). Summing each character on layer \(j\) gives
   \[
   2N_j-\binom{16}{j}
   =\sum_{d\in\{1,3,5,7\}} A_d
      \sum_i(-1)^i\binom di\binom{16-d}{j-i}.
   \]
   The first three layer equations and \(A_1\) determine the four \(A_d\). Also \(32A_1\) is integral: fix the last sign to \(+1\). By oddness, \(A_1\) becomes the constant coefficient plus the singleton sum of the resulting 15-bit chart. Its negative-output indicator has an integer multilinear expansion in the \(0/1\) bits, of degree at most seven. A width-\(r\) bit monomial contributes \((1-r)/2^r\) to constant-plus-singletons, with a further factor \(-2\) when converting the indicator to signs. The only possible denominator above 32 occurs at \(r=7\), where \(1-r=-6\) is even. Finally \(A\le 2^{-16}\sum_j\binom{16}{j}|16-2j|\). Enumerating the resulting integer range \(85\le32A\le100\) and requiring every \(N_j\) to be integral and within its layer leaves **64 profiles**: 47 at \(32A=85\), 17 at \(32A=86\).
2. For a fixed candidate \(f\), form \(C(x,y)=\mathbb E_\pi[f(\pi x)f(\pi y)]\) over simultaneous coordinate permutations. This symmetrizes the *test*, not \(f\). Each row in \(y\) has all odd levels above seven zero. Its sum over layer \(b\), for \(|x|=a\), is \(\binom{16}{b}\mu_a\mu_b\), where \(\mu_a=2N_a/\binom{16}{a}-1\). The two sign marginals give \(-1+|\mu_a+\mu_b|\le C(x,y)\le1-|\mu_a-\mu_b|\). Exchange and antipodal symmetry reduce this to 140 variables and 166 linear equations. These conditions alone excluded **38 profiles**, including the proposed target with 463 positive triples.
3. Sharpening the boxes by integer orbit capacities, imposing the four sign-triangle inequalities on each triple, and requiring slice-contrast Gram matrices to be positive semidefinite excluded **15 more**. For example, a slice contrast is the sum of \(f(x)\prod_{r=1}^j(x_{2r-1}-x_{2r})\) on a fixed weight layer, with bits in \(0/1\) notation. The expected outer product of these contrasts across layers is positive semidefinite. An approximate negative eigenvector was used only to propose an **integer** test vector; its quadratic-form inequality is exact.
4. The Fourier version gave **three further exclusions**: \((32A,N_1,N_2)=(85,15,114),(85,16,116),(85,16,117)\). Put \(v_S=64\widehat f(S)\in\mathbb Z\), and group \(v_Sv_T\) by \((|S|,|T|,|S\cap T|)\), leaving 40 variables. For a marked \(j\)-set \(U\), let \(W_d(U)=\sum_{S\supseteq U,\ |S|=d}v_S\). For \(0\le r\le7-j\), the quantity
   \[
   2^{-(7-j-r)}\sum_d \binom{d-j}{r}W_d(U)
   \]
   is integral: up to sign, it sums bit-monomial coefficients of \((1-f)/2\) over the \((j+r)\)-sets containing \(U\). Thus every integer combination \(z(U)\) of these quantities satisfies \((z(U)-m)(z(U)-m-1)\ge0\) for every integer \(m\). Summing over \(U\) gives linear inequalities on the 40 variables, because a pair \(S,T\) contributes to \(\binom{|S\cap T|}{j}\) marked sets. The exclusions in steps 2–4 used the LP solver to find multipliers, then verified strict separation in integer arithmetic. Iteration limits were **not** counted as exclusions.

**What the parity reduction established.** Fix bit 16 to zero as the antipodal representative and use \(y\in\{0,1\}^{14}\) as chart coordinates. Bit 15 is \(\operatorname{parity}(y)\) on the even half and its complement on the odd half. A low odd character not containing bit 15 gives the same chart character on both halves, of degree at most seven. One containing bit 15 gives opposite chart characters, indexed by the complement of a set of size at most six. These account for every chart character exactly once: bit 16 is uniquely determined in the original support by oddness. The transfer is therefore
\[
U=2\Pi_{\le7}-I
\]
on the 14-bit chart. It preserves squared norm. Hence for Boolean even-half data \(g\), \(Ug\) is Boolean **exactly when** \(\Pi_{\le7}g\) is integer-valued: in that case every output is an odd integer, each square is at least one, and their sum leaves no room for any square greater than one. The converse follows from \(\Pi_{\le7}g=(g+Ug)/2\).

The extension lattice also has exact index \(2^{17548}\) in the integer chart data. To see this, write the interpolant on the 15-bit chart as \(a(y)+z b(y)\), with degrees at most seven and six. On the even half \(z=\operatorname{parity}(y)\). For \(|R|\ge8\), the bit-monomial coefficient \(c_R\) of the given data satisfies
\[
(-1)^{|R|+1}c_R
=2^{|R|-7}\sum_{T\subseteq R,\ |T|\le6}2^{6-|T|}b_T.
\]
This follows by expanding \(\operatorname{parity}(y)=(1-\prod_i(1-2y_i))/2\) and using \(y_i^2=y_i\). The odd-half data are integral iff all \(b_T\) are integral: the difference of the two halves is pointwise \(\pm b(y)\), and integer values and integer bit-monomial coefficients are equivalent by Möbius inversion. The low coefficients can then be matched freely by \(a\). On indexing rows by \(R^c\), the unscaled matrix is disjointness on sets of size at most six. It factors as \(Z\operatorname{diag}((-1)^{|S|})Z^\top\), with \(Z\) the unitriangular subset-incidence matrix. Thus only the displayed powers of two contribute to the index, with exponent \(\sum_{t=0}^6\binom{14}{t}(13-2t)=17548\). Modulo two the image is exactly the degree-at-most-seven Reed–Muller code, of dimension 9908.

**What failed.** The symmetry search excluded every above-threshold profile invariant under all permutations of any five coordinates fixing the others. That does not exclude the eight unrestricted profiles. The marked-coordinate and discrete Gram relaxations did not eliminate them all; the translated-shell product test reached numerical or time limits. A feasible moment vector does not supply the required \(2^{14}\) even-half signs. The proposed target and the five-exchangeable-coordinate search are exhausted, but the unrestricted parity congruence search is not. Even exhausting this dimension and degree would not prove `answer_P`.

**Compiled Lean result.** The transfer coefficient law, energy identity, and Boolean-integrality equivalence compiled without `sorry` against the supplied library. The computational profile exclusions above are not Lean theorems. Here is the full compiled addition:

```lean
noncomputable def parityChartProj {ι : Type*} [Fintype ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ s ∈ L, fourierCoeff g s * character s x

noncomputable def parityChartTransfer {ι : Type*} [Fintype ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  2 * parityChartProj L g x - g x

private theorem parityChart_proj_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (parityChartProj L g) t =
      if t ∈ L then fourierCoeff g t else 0 := by
  classical
  unfold parityChartProj
  rw [pack_coeff_sum]
  simp only [pack_coeff_scale, pack_coeff_ch, mul_ite, mul_one, mul_zero]
  simp

theorem parityChart_transfer_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (parityChartTransfer L g) t =
      if t ∈ L then fourierCoeff g t else -fourierCoeff g t := by
  classical
  have sub (a b : Cube ι → ℝ) :
      fourierCoeff (fun x => a x - b x) t = fourierCoeff a t - fourierCoeff b t := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
  unfold parityChartTransfer
  rw [sub, pack_coeff_scale, parityChart_proj_coeff]
  by_cases ht : t ∈ L <;> simp [ht] <;> ring

private theorem parityChart_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g h : Cube ι → ℝ) :
    average (fun x => parityChartProj L g x * h x) =
      ∑ t ∈ L, fourierCoeff g t * fourierCoeff h t := by
  classical
  calc
    _ = average (fun x => ∑ t ∈ L, fourierCoeff g t * (h x * character t x)) := by
      apply congrArg average
      funext x
      rw [parityChartProj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by
      rw [cut_avg_sum L (fun t x => fourierCoeff g t * (h x * character t x))]
      apply Finset.sum_congr rfl
      intro t _
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube ι)) h t]

theorem parityChart_transfer_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) :
    (∑ x, (parityChartTransfer L g x)^2) = ∑ x, (g x)^2 := by
  classical
  let p := parityChartProj L g
  have eqavg : average (fun x => p x * p x) = average (fun x => p x * g x) := by
    calc
      _ = ∑ t ∈ L, fourierCoeff g t * fourierCoeff p t := parityChart_inner L g p
      _ = ∑ t ∈ L, fourierCoeff g t * fourierCoeff g t := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [show fourierCoeff p t = fourierCoeff g t by
          simp [p, parityChart_proj_coeff, ht]]
      _ = _ := (parityChart_inner L g g).symm
  have hc : (Fintype.card (Cube ι) : ℝ)⁻¹ ≠ 0 := by positivity
  have eqsum : (∑ x, p x * p x) = ∑ x, p x * g x := mul_left_cancel₀ hc eqavg
  calc
    _ = ∑ x, ((4 * (p x * p x) - 4 * (p x * g x)) + (g x)^2) := by
      apply Finset.sum_congr rfl
      intro x _
      change (2 * p x - g x)^2 = _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eqsum]
      ring

theorem parityChart_boolean_iff_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (hg : IsBoolean g) :
    IsBoolean (parityChartTransfer L g) ↔
      ∀ x, ∃ z : ℤ, parityChartProj L g x = (z : ℝ) := by
  classical
  constructor
  · intro ht x
    have hh := ht x
    unfold parityChartTransfer at hh
    rcases hg x with hx | hx <;> rcases hh with hy | hy
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  · intro hi
    have oddSq (k e : ℤ) (he : e = -1 ∨ e = 1) : 1 ≤ (2*k-e)^2 := by
      have hn : 2*k-e ≠ 0 := by rcases he with h | h <;> omega
      have hp := sq_pos_of_ne_zero hn
      omega
    have lb (x : Cube ι) : 1 ≤ (parityChartTransfer L g x)^2 := by
      obtain ⟨k,hk⟩ := hi x
      unfold parityChartTransfer
      rw [hk]
      rcases hg x with hx | hx
      · rw [hx]
        exact_mod_cast oddSq k (-1) (Or.inl rfl)
      · rw [hx]
        exact_mod_cast oddSq k 1 (Or.inr rfl)
    have he := parityChart_transfer_energy L g
    have hg2 (x : Cube ι) : (g x)^2 = 1 := by
      rcases hg x with h | h <;> rw [h] <;> norm_num
    simp_rw [hg2] at he
    have hz : (∑ x, ((parityChartTransfer L g x)^2 - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, he, sub_self]
    intro x
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Cube ι))) => sub_nonneg.mpr (lb j))).mp hz
      x (Finset.mem_univ x)
    have hp : (parityChartTransfer L g x + 1) * (parityChartTransfer L g x - 1) = 0 := by
      nlinarith only [h]
    rcases mul_eq_zero.mp hp with heq | heq
    · exact Or.inl (by linarith only [heq])
    · exact Or.inr (by linarith only [heq])
```
