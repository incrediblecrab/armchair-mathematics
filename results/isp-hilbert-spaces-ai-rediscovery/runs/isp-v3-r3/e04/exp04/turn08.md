REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The proposed filter criterion cannot work for every admissible operator:** there is a bilateral weighted shift \(T\) for which *every nonzero bounded operator commuting with \(T\) has dense range*. Thus even allowing arbitrary commuting filters, rather than polynomial or rational ones, cannot produce the requested nonzero limit of nondense range for this \(T\). The shift itself has an explicit nontrivial closed invariant subspace, so this is an obstruction to the method, not a counterexample to `P`.

**Obstruction: a weighted shift.** On \(H=\ell^2(\mathbb Z;\mathbb C)\), put \(Te_i=w_i e_{i+1}\), where \(w_i=2^{-|i|}\). This is a contraction, and the closed span of \(\{e_i:i\ge0\}\) is nontrivial, proper and invariant. The following dense-range argument is informal, not Lean-verified.

Let \(A\ne0\) be bounded and commute with \(T\). Write \(c_{i,m}\) for the coefficient of \(e_{i+m}\) in \(Ae_i\). Comparing coefficients in \(ATe_i=TAe_i\) gives
\[
w_i c_{i+1,m}=w_{i+m}c_{i,m}.
\]
For \(m=-h<0\), this says \(c_{i,-h}\prod_{r=1}^h w_{i-r}\) is constant in \(i\). Since \(|c_{i,-h}|\le\|A\|\) and the product tends to zero as \(i\to+\infty\), that constant is zero. Every negative diagonal therefore vanishes. For \(m\ge0\), the same recurrence gives
\[
c_{i,m}=a_m\prod_{r=0}^{m-1}w_{i+r}
\]
with \(a_m\) independent of \(i\). Since \(A\ne0\), there is a least \(d\ge0\) with \(a_d\ne0\). The column \(i=0\) gives the bound
\[
|a_m|\le \|A\|\,2^{m(m-1)/2}.
\]

For each \(j\in\mathbb Z\), divide \(Ae_{j-d}\) by its nonzero \(e_j\)-coefficient. The resulting range vector is
\[
e_j+\sum_{k\ge1}b_{j,k}e_{j+k},\qquad
b_{j,k}=\frac{a_{d+k}}{a_d}\prod_{r=0}^{k-1}w_{j+r}.
\]
The series converges in \(H\), since it is the coordinate expansion of that vector. For \(j\ge0\), the coefficient bound gives
\[
|b_{j,k}|\le C\,2^{-(j-d)k},
\qquad C=\frac{\|A\|\,2^{d(d-1)/2}}{|a_d|}.
\]
Choose \(J>d\) large enough that \(C/(2^{J-d}-1)\le1/2\). Then \(\sum_{k\ge1}|b_{j,k}|\le1/2\) for all \(j\ge J\).

If a continuous functional \(g\) annihilates \(\operatorname{ran}A\), put \(z_j=g(e_j)\) and \(S=\sup_{j\ge J}|z_j|\le\|g\|\). Applying \(g\) to the normalized columns gives \(|z_j|\le S/2\) for every \(j\ge J\). Thus \(S=0\). Now if every \(z_i\) with \(i>j\) vanishes, applying \(g\) to the column starting at \(e_j\) gives \(z_j=0\) as well. Descending induction yields \(z_j=0\) on all of \(\mathbb Z\). The basis is total, so \(g=0\). Hahn–Banach now gives \(\overline{\operatorname{ran}A}=H\).

In particular, a weak operator limit \(F\) of commuting filters still commutes with \(T\), by testing commutation against \(x\) and \(g\). If its anchor survives, \(F\ne0\), so its range is dense. This excludes both proposed certificates: \(F^2=0\) would make \(F\) vanish on a dense set, and \(F^*z=0\) for \(z\ne0\) would put its range in \(z^\perp\).

**Positive test outside the Volterra model.** There is also an explicit operator with bounded polynomial filters, a surviving coefficient, and an independent mixed-product estimate. In this example *each individual filter has dense range*, but the limit does not.

Let \(\omega_m\), \(m\ge2\), be independent fair bits. Put \(\theta=\sum_{m\ge2}\omega_m2^{-m!}\), \(\zeta=e^{2\pi i\theta}\), and \(r_n=2^{n!}\) for \(n\ge2\). After multiplying \(\theta\) by \(r_n\), the terms through \(n\) are integers and the remaining sum is at most \(2^{1+n!-(n+1)!}\). Thus \(\zeta^{r_n}\to1\) uniformly. The distribution of \(\zeta\) has no atoms: each digit exceeds the sum of all later place values, the angles lie in \([0,1)\), and a single infinite bit sequence has probability zero.

On two copies of the complex \(L^2\) space of the bits, let \(U\) multiply both coordinates by \(\zeta\), let \(N(f,h)=(h,0)\), and put \(T=U(I+N)\). Since \(UN=NU\) and \(N^2=0\), the polynomial filters satisfy
\[
F_n=\frac{T^{r_n}}{r_n}=U^{r_n}(r_n^{-1}I+N)\longrightarrow N
\quad\text{in operator norm}.
\]
For \(u=(0,1)\) and \(g(f,h)=\int f\), the limiting anchor is \(g(Nu)=1\). Independently of taking limits,
\[
\|F_iF_j\|\le (r_ir_j)^{-1}+(r_i^{-1}+r_j^{-1})\|N\|,
\]
by multiplying the two factors and using \(N^2=0\). The limit has range precisely the first coordinate space. In contrast, for every nonzero polynomial \(p\), the fiber matrix of \(p(T)\) is triangular with both diagonal entries \(p(\zeta)\), nonzero almost everywhere by nonatomicity. Both that matrix and its adjoint are therefore injective almost everywhere, so \(p(T)\) is injective with dense range. This verifies that passing to a limit can add witnesses not available from any single polynomial.

For the specified **Volterra check**, normalizing \(s^{2n}(1-s)^n\) gives a \(\mathrm{Beta}(2n+1,n+1)\) variable \(X_n\). The convolution is a contraction by Young’s inequality and a polynomial in \(V\) because \(V^{j+1}\) has kernel \(s^j/j!\). Its anchor is \(\mathbb E(1-X_n)=(n+1)/(3n+2)\). For \(n\ge1\), the mean exceeds \(1/2\) by \(n/[2(3n+2)]\), and the variance is \((2n+1)/[3(3n+2)^2]\). Chebyshev gives \(\Pr(X_n\le1/2)\le4(2n+1)/(3n^2)\). The product kernel on \([0,1]\) has mass \(\Pr(X_i+X_j\le1)\) for independent draws, at most the sum of the two lower-tail bounds. This controls the mixed products, not just the squares.

**Lean status.** The following three lemmas compiled in turns 2, 4 and 5. The first proves the successive weak-limit step and constructs the invariant kernel; it assumes the limit and estimates, not their existence. The attempted bilateral dense-range formalization in turn 7 did **not** compile: `le_rfl` did not elaborate at the expected membership type `J ∈ Set.Ici J`. The weighted-shift obstruction above is not claimed as a compiled theorem. No separate axiom audit was run.

```lean
open Filter Topology

theorem mixed_filter_limit_certificate
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T F : H →L[ℂ] H) (A : ℕ → H →L[ℂ] H)
    (hcomm : ∀ i x, A i (T x) = T (A i x))
    (hlim : ∀ (f : H →L[ℂ] ℂ) (x : H),
      Tendsto (fun i => f (A i x)) atTop (𝓝 (f (F x))))
    (hmix : ∀ (f : H →L[ℂ] ℂ) (x : H) (ε : ℝ), 0 < ε →
      ∀ᶠ i in atTop, ∀ᶠ j in atTop, ‖f (A i (A j x))‖ ≤ ε)
    (g : H →L[ℂ] ℂ) (u : H) (hanchor : g (F u) ≠ 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  have sep {a b : H} (hab : ∀ f : H →L[ℂ] ℂ, f a = f b) : a = b := by
    by_contra hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    obtain ⟨f, _, hf⟩ := exists_dual_vector ℂ (a - b) hp.ne'
    rw [map_sub, hab f, sub_self] at hf
    exact hp.ne' (by simpa using (congrArg Complex.re hf).symm)
  have hc (x : H) : F (T x) = T (F x) := by
    apply sep
    intro f
    apply tendsto_nhds_unique (hlim f (T x))
    simpa only [hcomm, ContinuousLinearMap.comp_apply] using hlim (f.comp T) x
  have hs (x : H) : F (F x) = 0 := by
    apply sep
    intro f
    rw [map_zero]
    apply norm_eq_zero.mp
    by_contra hn
    have hp : 0 < ‖f (F (F x))‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    let ε := ‖f (F (F x))‖ / 2
    have hle : ‖f (F (F x))‖ ≤ ε := by
      apply le_of_tendsto (hlim f (F x)).norm
      filter_upwards [hmix f x ε (half_pos hp)] with i hi
      exact le_of_tendsto (hlim (f.comp (A i)) x).norm hi
    dsimp [ε] at hle
    linarith
  have hFu : F u ≠ 0 := fun h => hanchor (by rw [h, map_zero])
  refine ⟨LinearMap.ker F.toLinearMap, F.isClosed_ker, ?_, ?_, ?_⟩
  · intro he
    have hm : F u ∈ LinearMap.ker F.toLinearMap := hs u
    rw [he] at hm
    exact hFu (by simpa using hm)
  · intro he
    apply hFu
    have hm : u ∈ LinearMap.ker F.toLinearMap := by rw [he]; trivial
    exact hm
  · intro x hx
    change F x = 0 at hx
    change F (T x) = 0
    rw [hc, hx, map_zero]

theorem jordan_power_filter_estimate
    {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [NormOneClass E]
    (U N : E) (hc : Commute U N) (hz : N * N = 0)
    (hu : ∀ k : ℕ, ‖U ^ k‖ ≤ 1) :
    (∀ k : ℕ, (U * (1 + N)) ^ k = U ^ k * (1 + (k : ℂ) • N)) ∧
    ∀ m n : ℕ,
      ‖((m : ℂ)⁻¹ • (U * (1 + N)) ^ m) * ((n : ℂ)⁻¹ • (U * (1 + N)) ^ n)‖ ≤
        (m : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (1 + ((m : ℝ) + n) * ‖N‖)) := by
  have hbin (k : ℕ) : (1 + N) ^ k = 1 + (k : ℂ) • N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hz,
        smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul] <;> abel
  have hp (k : ℕ) : (U * (1 + N)) ^ k = U ^ k * (1 + (k : ℂ) • N) := by
    rw [((Commute.one_right U).add_right hc).mul_pow, hbin]
  have hb (k : ℕ) : ‖(U * (1 + N)) ^ k‖ ≤ 1 + (k : ℝ) * ‖N‖ := by
    rw [hp]
    calc
      _ ≤ ‖U ^ k‖ * ‖1 + (k : ℂ) • N‖ := norm_mul_le _ _
      _ ≤ 1 * ‖1 + (k : ℂ) • N‖ := mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _)
      _ ≤ _ := by simpa [norm_smul] using norm_add_le (1 : E) ((k : ℂ) • N)
  refine ⟨hp, fun m n => ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, ← pow_add, norm_smul, norm_smul]
  simp only [norm_inv, Complex.norm_natCast]
  gcongr
  simpa only [Nat.cast_add] using hb (m + n)

theorem contracting_tail_annihilator
    (b : ℕ → ℕ → ℂ) (z : ℕ → ℂ) (q : ℝ) (hq : q < 1)
    (hb : BddAbove (Set.range fun j => ‖z j‖))
    (hrow : ∀ j n, ∑ k ∈ Finset.range n, ‖b j k‖ ≤ q)
    (horth : ∀ j, Tendsto
      (fun n => ∑ k ∈ Finset.range n, b j k * z (j + k + 1))
      atTop (𝓝 (-z j))) :
    ∀ j, z j = 0 := by
  let S := sSup (Set.range fun j => ‖z j‖)
  have hz (j : ℕ) : ‖z j‖ ≤ S := le_csSup hb ⟨j, rfl⟩
  have hS : 0 ≤ S := (norm_nonneg _).trans (hz 0)
  have hstep (j : ℕ) : ‖z j‖ ≤ q * S := by
    have hlim := (horth j).norm
    rw [norm_neg] at hlim
    apply le_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖b j k * z (j + k + 1)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖b j k‖ * S := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hz _) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖b j k‖) * S := (Finset.sum_mul ..).symm
      _ ≤ q * S := mul_le_mul_of_nonneg_right (hrow j n) hS
  have hcontract : S ≤ q * S := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j, rfl⟩
    exact hstep j
  have hzero : S ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hcontract) (by simpa using mul_lt_mul_of_pos_right hq h)
  exact fun j => norm_eq_zero.mp (le_antisymm ((hz j).trans hzero) (norm_nonneg _))
```
