```lean
open scoped Polynomial
open MvPolynomial

def mateWeight (B : ℕ) (m : Fin 3 →₀ ℕ) : ℕ :=
  m 0 + (B + 2) * (m 1 + (B + 2) * m 2)

theorem mateWeight_injective_on_box (B : ℕ) {m n : Fin 3 →₀ ℕ}
    (hm : ∀ i, m i ≤ B) (hn : ∀ i, n i ≤ B)
    (he : mateWeight B m = mateWeight B n) : m = n := by
  have digits {i j s t : ℕ} (hi : i < B+2) (hj : j < B+2)
      (h : i + (B+2)*s = j + (B+2)*t) : i = j ∧ s = t := by
    have e := congrArg (· % (B+2)) h
    have hij : i = j := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using e
    subst j
    exact ⟨rfl, mul_left_cancel₀ (by omega : B+2 ≠ 0) (Nat.add_left_cancel h)⟩
  obtain ⟨h0, ht⟩ := digits (i := m 0) (j := n 0)
    (by have := hm 0; omega) (by have := hn 0; omega) he
  obtain ⟨h1, h2⟩ := digits (i := m 1) (j := n 1)
    (by have := hm 1; omega) (by have := hn 1; omega) ht
  apply Finsupp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem mate_distinct_degrees_sum {K ι : Type*} [Field K]
    (s : Finset ι) (v : ι → K[X]) (hs : s.Nonempty)
    (hn : ∀ i ∈ s, v i ≠ 0)
    (hi : ∀ i ∈ s, ∀ j ∈ s, (v i).natDegree = (v j).natDegree → i = j) :
    ∑ i ∈ s, v i ≠ 0 := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s (fun i => (v i).natDegree) hs
  intro hz
  let k := (v a).natDegree
  have coeffsum (t : Finset ι) :
      (∑ i ∈ t, v i).coeff k = ∑ i ∈ t, (v i).coeff k := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hit ih => simp only [Finset.sum_insert hit, Polynomial.coeff_add, ih]
  have onlyA : (∑ i ∈ s, (v i).coeff k) = (v a).coeff k := by
    apply Finset.sum_eq_single a
    · intro j hj hja
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_ne (hmax j hj) (fun h => hja (hi j hj a ha h)))
    · intro h
      exact (h ha).elim
  have e : (v a).coeff k = 0 := by
    rw [← onlyA, ← coeffsum, hz]
    simp
  exact (Polynomial.leadingCoeff_ne_zero.mpr (hn a ha)) e

theorem mate_no_low_degree_relation {K : Type*} [Field K]
    (B D : ℕ) (hD : 0 < D) (ρ : MvPolynomial (Fin 3) K →ₐ[K] K[X])
    (hx : ∀ i, ρ (X i) ≠ 0)
    (d0 : (ρ (X 0)).natDegree = D)
    (d1 : (ρ (X 1)).natDegree = (B+2)*D)
    (d2 : (ρ (X 2)).natDegree = ((B+2)*(B+2))*D)
    (p : MvPolynomial (Fin 3) K) (hp : p ≠ 0)
    (hbox : ∀ m ∈ p.support, ∀ i, m i ≤ B) : ρ p ≠ 0 := by
  classical
  let v (m : Fin 3 →₀ ℕ) := ρ (monomial m (p.coeff m))
  have hc (c : K) : ρ (C c) = Polynomial.C c := ρ.commutes c
  have term (m : Fin 3 →₀ ℕ) :
      v m = Polynomial.C (p.coeff m) * ρ (X 0)^m 0 * ρ (X 1)^m 1 * ρ (X 2)^m 2 := by
    have mono : monomial m (p.coeff m) = C (p.coeff m) *
        ∏ i : Fin 3, (X i : MvPolynomial (Fin 3) K) ^ m i := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      simp
    change ρ (monomial m (p.coeff m)) = _
    rw [mono, map_mul, hc, map_prod, Fin.prod_univ_three]
    simp only [map_pow]
    ring
  have props (m : Fin 3 →₀ ℕ) (hm : m ∈ p.support) :
      v m ≠ 0 ∧ (v m).natDegree = mateWeight B m * D := by
    have hcoeff : p.coeff m ≠ 0 := by simpa using hm
    have hc' := Polynomial.C_ne_zero.mpr hcoeff
    have h0 := pow_ne_zero (m 0) (hx 0)
    have h1 := pow_ne_zero (m 1) (hx 1)
    have h2 := pow_ne_zero (m 2) (hx 2)
    rw [term]
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hc' h0) h1) h2, ?_⟩
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hc' h0) h1) h2,
      Polynomial.natDegree_mul (mul_ne_zero hc' h0) h1, Polynomial.natDegree_mul hc' h0,
      Polynomial.natDegree_C]
    simp only [Polynomial.natDegree_pow, d0, d1, d2, mateWeight]
    ring
  have hs : p.support.Nonempty := by
    by_contra! h
    apply hp
    simpa [h] using p.as_sum
  have he : ρ p = ∑ m ∈ p.support, v m := by
    simpa only [map_sum, v] using congrArg ρ p.as_sum
  rw [he]
  apply mate_distinct_degrees_sum _ _ hs (fun m hm => (props m hm).1)
  intro m hm n hn h
  rw [(props m hm).2, (props n hn).2] at h
  exact mateWeight_injective_on_box B (hbox m hm) (hbox n hn)
    (mul_right_cancel₀ (Nat.ne_of_gt hD) h)

noncomputable def mateControl {K : Type*} [CommRing K] (m n : ℕ) :
    MvPolynomial (Fin 3) K :=
  X 0 - (X 1 - (X 0)^m) * (X 2 - (X 0)^n)

theorem mate_control_bounded_slice_maps_constant {K : Type*} [Field K]
    (B : ℕ) (p : MvPolynomial (Fin 3) K)
    (hbox : ∀ m ∈ p.support, ∀ i, m i ≤ B)
    (h0 : aeval (fun _ : Fin 3 => (0 : K)) p ≠ 0)
    (ρ : MvPolynomial (Fin 3) K →ₐ[K] K[X])
    (hf : ρ (mateControl (B+2) ((B+2)*(B+2))) = 0) (hp : ρ p = 0) :
    ∀ q, ∃ t : K, ρ q = Polynomial.C t := by
  let R := MvPolynomial (Fin 3) K
  let ε : R →ₐ[K] K := aeval (fun _ => 0)
  let m := B+2
  let n := m*m
  have hm : 1 < m := by dsimp [m]; omega
  have hn : 1 < n := by dsimp [n]; nlinarith
  let Z := ρ (X 0)
  let U := ρ (X 1) - Z^m
  let V := ρ (X 2) - Z^n
  have hz : Z = U*V := by
    change ρ (X 0 - (X 1 - (X 0)^m) * (X 2 - (X 0)^n)) = 0 at hf
    simpa only [map_sub, map_mul, map_pow, sub_eq_zero] using hf
  have hx : ρ (X 1) = U + Z^m := (sub_add_cancel _ _).symm
  have hy : ρ (X 2) = V + Z^n := (sub_add_cancel _ _).symm
  have common (T : K[X]) (ht : ∀ i : Fin 3, T ∣ ρ (X i)) : T.natDegree = 0 := by
    let π := Ideal.Quotient.mkₐ K (Ideal.span {T})
    let c : K →ₐ[K] K[X] := Polynomial.CAlgHom
    have e : π.comp ρ = (π.comp c).comp ε := by
      apply MvPolynomial.algHom_ext
      intro i
      change π (ρ (X i)) = π (c (ε (X i)))
      rw [show ε (X i) = 0 from aeval_X _ _, map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (ht i))
    have atp := DFunLike.congr_fun e p
    change π (ρ p) = π (Polynomial.C (ε p)) at atp
    rw [hp, map_zero] at atp
    have hd : T ∣ Polynomial.C (ε p) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp atp.symm)
    exact Nat.eq_zero_of_le_zero (by
      simpa only [Polynomial.natDegree_C] using
        Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr h0))
  have bounds : U.natDegree = 0 ∧ V.natDegree = 0 := by
    by_cases hZ : Z = 0
    · have h1 : ρ (X 1) = U := by simpa [hZ, show m ≠ 0 by omega] using hx
      have h2 : ρ (X 2) = V := by simpa [hZ, show n ≠ 0 by omega] using hy
      rcases mul_eq_zero.mp (hz.symm.trans hZ) with hU | hV
      · refine ⟨by simp [hU], common V ?_⟩
        intro i
        fin_cases i
        · change V ∣ Z
          rw [hZ]; exact dvd_zero _
        · change V ∣ ρ (X 1)
          rw [h1, hU]; exact dvd_zero _
        · change V ∣ ρ (X 2)
          rw [h2]
      · refine ⟨common U ?_, by simp [hV]⟩
        intro i
        fin_cases i
        · change U ∣ Z
          rw [hZ]; exact dvd_zero _
        · change U ∣ ρ (X 1)
          rw [h1]
        · change U ∣ ρ (X 2)
          rw [h2, hV]; exact dvd_zero _
    have hUV : U*V ≠ 0 := hz ▸ hZ
    have dw : Z.natDegree = U.natDegree + V.natDegree := by
      rw [hz, Polynomial.natDegree_mul (left_ne_zero_of_mul hUV) (right_ne_zero_of_mul hUV)]
    by_cases hD : 0 < Z.natDegree
    · have dom (S : K[X]) (hs : S.natDegree ≤ Z.natDegree) (k : ℕ) (hk : 1 < k) :
          (S+Z^k).natDegree = k*Z.natDegree := by
        have big : Z.natDegree < k*Z.natDegree := by
          simpa using Nat.mul_lt_mul_of_pos_right hk hD
        have upper := Polynomial.natDegree_add_le S (Z^k)
        have lower := Polynomial.natDegree_sub_le (S+Z^k) S
        rw [show S+Z^k-S = Z^k by abel] at lower
        simp only [Polynomial.natDegree_pow] at upper lower
        omega
      have d1 : (ρ (X 1)).natDegree = m*Z.natDegree :=
        (congrArg Polynomial.natDegree hx).trans (dom U (by omega) m hm)
      have d2 : (ρ (X 2)).natDegree = n*Z.natDegree :=
        (congrArg Polynomial.natDegree hy).trans (dom V (by omega) n hn)
      have nonz (i : Fin 3) : ρ (X i) ≠ 0 := by
        fin_cases i
        · exact hZ
        · change ρ (X 1) ≠ 0
          intro h
          rw [h, Polynomial.natDegree_zero] at d1
          exact (Nat.ne_of_gt (Nat.mul_pos (by omega : 0 < m) hD)) d1.symm
        · change ρ (X 2) ≠ 0
          intro h
          rw [h, Polynomial.natDegree_zero] at d2
          exact (Nat.ne_of_gt (Nat.mul_pos (by omega : 0 < n) hD)) d2.symm
      have hpn : p ≠ 0 := fun h => h0 (by rw [h, map_zero])
      exact (mate_no_low_degree_relation B Z.natDegree hD ρ nonz rfl d1 d2 p hpn hbox hp).elim
    · omega
  obtain ⟨u, hu⟩ : ∃ t : K, U = Polynomial.C t :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero bounds.1⟩
  obtain ⟨v, hv⟩ : ∃ t : K, V = Polynomial.C t :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero bounds.2⟩
  have zc : Z = Polynomial.C (u*v) := by rw [hz, hu, hv, map_mul]
  have varc (i : Fin 3) : ∃ t : K, ρ (X i) = Polynomial.C t := by
    fin_cases i
    · exact ⟨_, zc⟩
    · exact ⟨u+(u*v)^m, by change ρ (X 1) = _; rw [hx, hu, zc, map_add, map_pow]⟩
    · exact ⟨v+(u*v)^n, by change ρ (X 2) = _; rw [hy, hv, zc, map_add, map_pow]⟩
  intro q
  induction q using MvPolynomial.induction_on with
  | C t => exact ⟨t, ρ.commutes t⟩
  | add q r hq hr =>
    obtain ⟨s, hs⟩ := hq
    obtain ⟨t, ht⟩ := hr
    exact ⟨s+t, by rw [map_add, hs, ht, map_add]⟩
  | mul_X q i hq =>
    obtain ⟨s, hs⟩ := hq
    obtain ⟨t, ht⟩ := varc i
    exact ⟨s*t, by rw [map_mul, hs, ht, map_mul]⟩
```
