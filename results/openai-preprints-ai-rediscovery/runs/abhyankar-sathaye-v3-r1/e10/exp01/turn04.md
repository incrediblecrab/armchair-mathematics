```lean
open MvPolynomial

noncomputable def lfScale {ι : Type*} (w : ι → ℕ) :
    MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ) :=
  MvPolynomial.aeval (fun i => Polynomial.C (X i) * Polynomial.X ^ w i)

theorem lfScale_X {ι : Type*} (w : ι → ℕ) (i : ι) :
    lfScale w (X i) = Polynomial.C (X i) * Polynomial.X ^ w i :=
  MvPolynomial.aeval_X _ _

noncomputable def lfDegree {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) : ℕ :=
  (lfScale w p).natDegree

noncomputable def lfInitial {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ := (lfScale w p).leadingCoeff

theorem lfScale_piece {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) (k : ℕ) :
    lfScale w ((lfScale w p).coeff k) =
      Polynomial.C ((lfScale w p).coeff k) * Polynomial.X ^ k := by
  classical
  have sc (a : ℂ) : lfScale w (C a) = Polynomial.C (C a) := (lfScale w).commutes a
  have cf (t : Polynomial (MvPolynomial ι ℂ)) (x : MvPolynomial ι ℂ) (d j : ℕ) :
      (t * (Polynomial.C x * Polynomial.X ^ d)).coeff j =
        if d ≤ j then t.coeff (j - d) * x else 0 := by
    simp only [← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
  induction p using MvPolynomial.induction_on generalizing k with
  | C a =>
    by_cases h : k = 0
    · subst k
      simp [sc]
    · simp [sc, Polynomial.coeff_C, h]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq, add_mul]
  | mul_X p i hp =>
    by_cases h : w i ≤ k
    · simp only [map_mul, lfScale_X, cf, if_pos h, hp]
      have e : (Polynomial.X : Polynomial (MvPolynomial ι ℂ)) ^ k =
          Polynomial.X ^ (k - w i) * Polynomial.X ^ w i := by
        rw [← pow_add, Nat.sub_add_cancel h]
      rw [e]
      ring
    · simp only [map_mul, lfScale_X, cf, if_neg h, map_zero, zero_mul]

theorem lfScale_initial {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) :
    lfScale w (lfInitial w p) =
      Polynomial.C (lfInitial w p) * Polynomial.X ^ lfDegree w p :=
  lfScale_piece w p _

theorem lf_lower_of_initial_dvd {ι : Type*} (w : ι → ℕ)
    {p F : MvPolynomial ι ℂ} (hD : 0 < lfDegree w p)
    (hd : lfInitial w F ∣ lfInitial w p) :
    ∃ H : MvPolynomial ι ℂ, lfDegree w (p - F * H) < lfDegree w p := by
  classical
  obtain ⟨H, hH⟩ := hd
  have hP : lfScale w p ≠ 0 := by
    intro hz
    simpa [lfDegree, hz] using hD
  have hp : lfInitial w p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hf : lfInitial w F ≠ 0 := fun h => hp (by rw [hH, h, zero_mul])
  have hF : lfScale w F ≠ 0 := fun h => hf (by simp [lfInitial, h])
  have prodEq :
      Polynomial.C (lfInitial w p) * Polynomial.X ^ lfDegree w p =
        (Polynomial.C (lfInitial w F) * Polynomial.X ^ lfDegree w F) * lfScale w H := by
    calc
      _ = lfScale w (lfInitial w p) := (lfScale_initial w p).symm
      _ = _ := by rw [hH, map_mul, lfScale_initial]
  have mn (x : MvPolynomial ι ℂ) (d : ℕ) (hx : x ≠ 0) :
      (Polynomial.C x * Polynomial.X ^ d : Polynomial (MvPolynomial ι ℂ)) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hx) (pow_ne_zero _ Polynomial.X_ne_zero)
  have md (x : MvPolynomial ι ℂ) (d : ℕ) (hx : x ≠ 0) :
      (Polynomial.C x * Polynomial.X ^ d : Polynomial (MvPolynomial ι ℂ)) .natDegree = d := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hx)
      (pow_ne_zero _ Polynomial.X_ne_zero)]
    simp
  have hh : lfScale w H ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at prodEq
    exact mn _ _ hp prodEq
  have sameD : (lfScale w (F * H)).natDegree = (lfScale w p).natDegree := by
    have e := congrArg Polynomial.natDegree prodEq
    rw [Polynomial.natDegree_mul (mn _ _ hf) hh, md _ _ hp, md _ _ hf] at e
    rw [map_mul, Polynomial.natDegree_mul hF hh]
    exact e.symm
  have sameL : (lfScale w p).leadingCoeff = (lfScale w (F * H)).leadingCoeff := by
    rw [map_mul, Polynomial.leadingCoeff_mul]
    simpa [Polynomial.leadingCoeff_mul, lfInitial] using
      congrArg Polynomial.leadingCoeff prodEq
  refine ⟨H, ?_⟩
  change (lfScale w (p - F * H)).natDegree < (lfScale w p).natDegree
  rw [map_sub]
  have hle := Polynomial.natDegree_sub_le (lfScale w p) (lfScale w (F * H))
  rw [sameD, max_self] at hle
  apply lt_of_le_of_ne hle
  intro he
  have hn : lfScale w p - lfScale w (F * H) ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at he
    exact (Nat.ne_of_gt hD) he.symm
  apply (Polynomial.leadingCoeff_ne_zero.mpr hn)
  change (lfScale w p - lfScale w (F * H)).coeff
    (lfScale w p - lfScale w (F * H)).natDegree = 0
  rw [he, Polynomial.coeff_sub, sub_eq_zero]
  simpa only [Polynomial.leadingCoeff, sameD] using sameL

theorem lf_bounded_lift {ι A : Type*} [CommRing A] [Algebra ℂ A]
    (w : ι → ℕ) (ρ : MvPolynomial ι ℂ →ₐ[ℂ] A)
    (F : MvPolynomial ι ℂ) (hF : ρ F = 0) (y : A) (B : ℕ)
    (hbad : ∀ p, ρ p = y → B < lfDegree w p → lfInitial w F ∣ lfInitial w p)
    (hy : ∃ p, ρ p = y) :
    ∃ p, ρ p = y ∧ lfDegree w p ≤ B := by
  obtain ⟨p₀, hp₀⟩ := hy
  suffices lift : ∀ d : ℕ, ∀ p, lfDegree w p = d → ρ p = y →
      ∃ q, ρ q = y ∧ lfDegree w q ≤ B from lift _ p₀ rfl hp₀
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hd hp
    by_cases h : lfDegree w p ≤ B
    · exact ⟨p, hp, h⟩
    have hgt := Nat.lt_of_not_ge h
    obtain ⟨H, hH⟩ := lf_lower_of_initial_dvd w
      (lt_of_le_of_lt (Nat.zero_le B) hgt) (hbad p hp hgt)
    exact ih _ (lt_of_lt_of_eq hH hd) _ rfl
      (by rw [map_sub, map_mul, hF, zero_mul, sub_zero, hp])

theorem lf_at_one {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) :
    (lfScale w p).eval 1 = p := by
  have sc (a : ℂ) : lfScale w (C a) = Polynomial.C (C a) := (lfScale w).commutes a
  induction p using MvPolynomial.induction_on with
  | C a => rw [sc, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => simp [lfScale_X, hp]

theorem lf_constant_at_degree_zero {ι : Type*} (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (p : MvPolynomial ι ℂ) (hz : lfDegree w p = 0) :
    p = C (MvPolynomial.eval (fun _ => 0) p) := by
  have sc (a : ℂ) : lfScale w (C a) = Polynomial.C (C a) := (lfScale w).commutes a
  have atZero (q : MvPolynomial ι ℂ) :
      (lfScale w q).eval 0 = C (MvPolynomial.eval (fun _ => 0) q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [sc]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp => simp [lfScale_X, (hw i).ne']
  have he := Polynomial.eq_C_of_natDegree_eq_zero (p := lfScale w p) hz
  have same : (lfScale w p).eval 1 = (lfScale w p).eval 0 := by
    rw [he, Polynomial.eval_C, Polynomial.eval_C]
  exact (lf_at_one w p).symm.trans (same.trans (atZero p))

theorem lf_product_at_bound {A : Type*} [CommRing A] [IsDomain A]
    (p q : Polynomial A) (a b : ℕ) (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  by_cases pz : p = 0
  · simp [pz]
  by_cases qz : q = 0
  · simp [qz]
  by_cases pa : p.natDegree = a
  · by_cases qb : q.natDegree = b
    · subst a
      subst b
      rw [← Polynomial.natDegree_mul pz qz]
      change (p * q).leadingCoeff = p.leadingCoeff * q.leadingCoeff
      rw [Polynomial.leadingCoeff_mul]
    · have hlt : (p * q).natDegree < a + b := by
        rw [Polynomial.natDegree_mul pz qz]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < b by omega), mul_zero]
  · have hlt : (p * q).natDegree < a + b := by
      rw [Polynomial.natDegree_mul pz qz]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < a by omega), zero_mul]

theorem lf_filtered_piece {ι A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (w : ι → ℕ)
    (f : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial A) (τ : MvPolynomial ι ℂ →ₐ[ℂ] A)
    (hf : ∀ i, (f (X i)).natDegree ≤ w i)
    (ht : ∀ i, (f (X i)).coeff (w i) = τ (X i))
    (p : MvPolynomial ι ℂ) (k : ℕ) :
    (f ((lfScale w p).coeff k)).natDegree ≤ k ∧
      (f ((lfScale w p).coeff k)).coeff k = τ ((lfScale w p).coeff k) := by
  classical
  have sc (a : ℂ) : lfScale w (C a) = Polynomial.C (C a) := (lfScale w).commutes a
  have fc (a : ℂ) : f (C a) = Polynomial.C (algebraMap ℂ A a) := f.commutes a
  have tc (a : ℂ) : τ (C a) = algebraMap ℂ A a := τ.commutes a
  have cf (t : Polynomial (MvPolynomial ι ℂ)) (x : MvPolynomial ι ℂ) (d j : ℕ) :
      (t * (Polynomial.C x * Polynomial.X ^ d)).coeff j =
        if d ≤ j then t.coeff (j - d) * x else 0 := by
    simp only [← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
  induction p using MvPolynomial.induction_on generalizing k with
  | C a =>
    by_cases h : k = 0
    · subst k
      simp [sc, fc, tc]
    · simp [sc, Polynomial.coeff_C, h]
  | add p q hp hq =>
    obtain ⟨ap, bp⟩ := hp k
    obtain ⟨aq, bq⟩ := hq k
    simp only [map_add, Polynomial.coeff_add]
    exact ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le ap aq), by rw [bp, bq]⟩
  | mul_X p i hp =>
    by_cases hi : w i ≤ k
    · obtain ⟨ap, bp⟩ := hp (k - w i)
      simp only [map_mul, lfScale_X, cf, if_pos hi]
      have he := lf_product_at_bound (f ((lfScale w p).coeff (k - w i))) (f (X i))
        (k - w i) (w i) ap (hf i)
      rw [Nat.sub_add_cancel hi, bp, ht] at he
      exact ⟨le_trans Polynomial.natDegree_mul_le
        (show (f ((lfScale w p).coeff (k - w i))).natDegree + (f (X i)).natDegree ≤ k by
          have := hf i
          omega), he⟩
    · simp [lfScale_X, cf, hi]

theorem lf_filtered_top_bound {ι A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (w : ι → ℕ)
    (f : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial A) (τ : MvPolynomial ι ℂ →ₐ[ℂ] A)
    (hf : ∀ i, (f (X i)).natDegree ≤ w i)
    (ht : ∀ i, (f (X i)).coeff (w i) = τ (X i))
    (p : MvPolynomial ι ℂ) :
    (f p).natDegree ≤ lfDegree w p ∧ (f p).coeff (lfDegree w p) = τ (lfInitial w p) := by
  classical
  let s := lfScale w
  let D := (s p).natDegree
  have hw := lf_filtered_piece w f τ hf ht p
  have hx : p = ∑ k ∈ (s p).support, (s p).coeff k := by
    calc
      p = (s p).eval 1 := (lf_at_one w p).symm
      _ = _ := by simp [Polynomial.eval_eq_sum, Polynomial.sum]
  have expand := congrArg f hx
  rw [map_sum] at expand
  have indexBound (k) (hk : k ∈ (s p).support) : k ≤ D :=
    Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)
  constructor
  · have H (t : Finset ℕ) (hl : ∀ k ∈ t, k ≤ D) :
        (∑ k ∈ t, f ((s p).coeff k)).natDegree ≤ D := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert k t hn ih =>
        rw [Finset.sum_insert hn]
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le ((hw k).1.trans (hl k (Finset.mem_insert_self _ _)))
            (ih (fun l h => hl l (Finset.mem_insert_of_mem h))))
    rw [expand]
    exact H _ indexBound
  · change (f p).coeff D = τ ((s p).coeff D)
    calc
      _ = ∑ k ∈ (s p).support, (f ((s p).coeff k)).coeff D := by rw [expand]; simp
      _ = (f ((s p).coeff D)).coeff D := by
        apply Finset.sum_eq_single D
        · intro k hk hne
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (hw k).1 (lt_of_le_of_ne (indexBound k hk) hne))
        · intro h
          have hz : (s p).coeff D = 0 := by
            by_contra hn
            exact h (Polynomial.mem_support_iff.mpr hn)
          simp [hz]
      _ = _ := (hw D).2

theorem lf_coordinate_of_filtered_section {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (ρ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (hker : RingHom.ker ρ = Ideal.span {F})
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ a, ρ (b a) = a)
    (δ : MvPolynomial (Fin (m + 1)) ℂ → ℕ)
    (hred : ∀ r, δ (r - b (ρ r)) ≤ δ r)
    (hgrow : ∀ q, q ≠ 0 → δ q < δ (F * q)) :
    IsCoordinate (m + 1) F := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  let S := E.range
  have hc (a) : b a ∈ S := ⟨Polynomial.C a, by simp [E, Polynomial.eval₂AlgHom_apply]⟩
  have hF : F ∈ S := ⟨Polynomial.X, by simp [E, Polynomial.eval₂AlgHom_apply]⟩
  have allmem : ∀ d : ℕ, ∀ r, δ r = d → r ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hd
      have hm : r - b (ρ r) ∈ RingHom.ker ρ := by
        change ρ (r - b (ρ r)) = 0
        rw [map_sub, hsec, sub_self]
      rw [hker] at hm
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hm
      by_cases hz : q = 0
      · rw [hz, mul_zero, sub_eq_zero] at hq
        exact hq.symm ▸ hc (ρ r)
      have hlt : δ q < d := calc
        δ q < δ (F * q) := hgrow _ hz
        _ = δ (r - b (ρ r)) := congrArg δ hq.symm
        _ ≤ δ r := hred r
        _ = d := hd
      have he : b (ρ r) + F * q = r := by rw [← hq]; abel
      have hm' := S.add_mem (hc (ρ r)) (S.mul_mem hF (ih _ hlt q rfl))
      rwa [he] at hm'
  apply Problem.isCoordinate_of_single_chart F b []
  · simp
  · intro i
    simpa only [List.map_nil, List.prod_nil, one_mul] using allmem _ (X i) rfl

noncomputable def lfProjection {m : ℕ} {F : MvPolynomial (Fin (m+1)) ℂ}
    (e : (MvPolynomial (Fin (m+1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin (m+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))

noncomputable def lfParamWeight {ι κ : Type*}
    (ρ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial κ ℂ) (i : ι) : ℕ :=
  lfDegree (fun _ : κ => 1) (ρ (X i))

noncomputable def lfParamTop {ι κ : Type*}
    (ρ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial κ ℂ) :
    MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial κ ℂ :=
  aeval (fun i => lfInitial (fun _ : κ => 1) (ρ (X i)))

theorem lf_coordinate_of_initial_kernel {m : ℕ} (F : MvPolynomial (Fin (m+1)) ℂ)
    (e : (MvPolynomial (Fin (m+1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (hinit : RingHom.ker (lfParamTop (lfProjection e)) ≤
      Ideal.span {lfInitial (lfParamWeight (lfProjection e)) F}) :
    IsCoordinate (m+1) F := by
  classical
  let ρ := lfProjection e
  let w := lfParamWeight ρ
  let u : Fin m → ℕ := fun _ => 1
  let τ := lfParamTop ρ
  have hker : RingHom.ker ρ = Ideal.span {F} := by
    ext p
    change e (Ideal.Quotient.mk _ p) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hs : Function.Surjective ρ :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {F}))
  have hF : ρ F = 0 := show F ∈ RingHom.ker ρ from
    hker ▸ Ideal.subset_span (Set.mem_singleton F)
  by_cases hw : ∀ i, 0 < w i
  · have hpos : 0 < lfDegree w F := by
      by_contra hn
      have hc := lf_constant_at_degree_zero w hw F (Nat.eq_zero_of_not_pos hn)
      have ht := Problem.quotientPolynomial_totalDegree_pos (n := m+1) (by omega) (F := F) ⟨e⟩
      rw [hc, totalDegree_C] at ht
      omega
    let f := (lfScale u).comp ρ
    have hτ (i : Fin (m+1)) : τ (X i) = lfInitial u (ρ (X i)) := aeval_X _ _
    have top := lf_filtered_top_bound w f τ (fun _ => le_rfl) (fun i => (hτ i).symm)
    have lifts (j : Fin m) : ∃ p, ρ p = X j ∧ lfDegree w p ≤ 1 := by
      apply lf_bounded_lift w ρ F hF (X j) 1 ?_ (hs _)
      intro p hp hgt
      apply Ideal.mem_span_singleton.mp
      apply hinit
      change τ (lfInitial w p) = 0
      rw [← (top p).2]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt ?_ hgt
      change (lfScale u (ρ p)).natDegree ≤ 1
      rw [hp, lfScale_X]
      exact le_trans Polynomial.natDegree_mul_le (by simp [u])
    choose v hv hd using lifts
    let b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ := aeval v
    have hX (j : Fin m) : b (X j) = v j := aeval_X _ _
    have hb : ρ.comp b = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro j
      change ρ (b (X j)) = X j
      rw [hX, hv]
    let g := (lfScale w).comp b
    let t : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ :=
      aeval (fun j => (g (X j)).coeff (u j))
    have hg (j : Fin m) : (g (X j)).natDegree ≤ u j := by
      change lfDegree w (b (X j)) ≤ 1
      rw [hX]
      exact hd j
    have ht (j : Fin m) : t (X j) = (g (X j)).coeff (u j) := aeval_X _ _
    have back := lf_filtered_top_bound u g t hg (fun j => (ht j).symm)
    apply lf_coordinate_of_filtered_section F ρ hker b (fun a => DFunLike.congr_fun hb a)
      (lfDegree w)
    · intro r
      have hle : lfDegree w (b (ρ r)) ≤ lfDegree w r :=
        (back (ρ r)).1.trans (top r).1
      unfold lfDegree
      rw [map_sub]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl hle)
    · intro q hq
      have hq' : lfScale w q ≠ 0 := by
        intro hz
        apply hq
        rw [← lf_at_one w q, hz]
        simp
      have hF' : lfScale w F ≠ 0 := by
        intro hz
        simp [lfDegree, hz] at hpos
      unfold lfDegree at hpos ⊢
      rw [map_mul, Polynomial.natDegree_mul hF' hq']
      omega
  · push_neg at hw
    obtain ⟨i, hi⟩ := hw
    let a := MvPolynomial.eval (fun _ : Fin m => (0 : ℂ)) (ρ (X i))
    have hi0 : lfDegree u (ρ (X i)) = 0 := by change w i = 0; omega
    have hc : ρ (X i) = C a :=
      lf_constant_at_degree_zero u (fun _ => Nat.zero_lt_one) _ hi0
    have hdiv : F ∣ X i - C a := by
      apply Ideal.mem_span_singleton.mp
      rw [← hker]
      change ρ (X i - C a) = 0
      rw [map_sub, hc, show ρ (C a) = C a from ρ.commutes a, sub_self]
    let E := MvPolynomial.renameEquiv ℂ (Equiv.swap i (0 : Fin (m+1)))
    have ex : E (X i) = X 0 := by
      change rename (Equiv.swap i (0 : Fin (m+1))) (X i) = X 0
      simp
    have ec : E (C a) = C a := E.commutes a
    have hn : ¬ IsUnit (E F) := by
      intro hu
      have hu' := (hu.map E.symm).map ρ
      rw [AlgEquiv.symm_apply_apply, hF] at hu'
      exact not_isUnit_zero hu'
    have hdiv' : E F ∣ X 0 - rename Fin.succ (C a : MvPolynomial (Fin m) ℂ) := by
      simpa only [map_sub, ex, ec, rename_C] using map_dvd E hdiv
    obtain ⟨φ, j, hφ⟩ := Problem.axis_coordinate_of_dvd_graph (E F) (C a) hn hdiv'
    exact ⟨φ.trans E.symm, j, (congrArg E.symm hφ).trans (E.symm_apply_apply F)⟩
```
