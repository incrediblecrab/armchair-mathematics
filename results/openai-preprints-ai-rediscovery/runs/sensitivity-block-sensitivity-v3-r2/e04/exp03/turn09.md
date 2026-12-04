```lean
theorem sw_orbit_average {X G : Type} [Fintype X] [Fintype G]
    (e : G → Equiv.Perm X)
    (ht : ∀ x y : X, ∃ t : Equiv.Perm G, ∀ g, e (t g) x = e g y)
    (c : X → X → ℝ) :
    (∑ g, (∑ x, c x (e g x)) * (Fintype.card X : ℝ)) =
      ∑ _g : G, ∑ x, ∑ y, c x y := by
  classical
  have hrow (x y : X) : (∑ g, c x (e g x)) = ∑ g, c x (e g y) := calc
    _ = ∑ g, c x (e ((Classical.choose (ht x y)) g) x) :=
      (Equiv.sum_comp (Classical.choose (ht x y)) (fun g => c x (e g x))).symm
    _ = _ := by simp only [Classical.choose_spec (ht x y)]
  have hid (x : X) :
      (∑ g, c x (e g x)) * (Fintype.card X : ℝ) =
        (Fintype.card G : ℝ) * (∑ y, c x y) := calc
    _ = ∑ _y : X, ∑ g, c x (e g x) := by simp [nsmul_eq_mul, mul_comm]
    _ = ∑ y : X, ∑ g, c x (e g y) :=
      Finset.sum_congr rfl (fun y _ => hrow x y)
    _ = ∑ g, ∑ y, c x (e g y) := Finset.sum_comm
    _ = ∑ _g : G, ∑ y, c x y :=
      Finset.sum_congr rfl (fun g _ => Equiv.sum_comp (e g) (c x))
    _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = ∑ x, (∑ g, c x (e g x)) * (Fintype.card X : ℝ) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ x, (Fintype.card G : ℝ) * (∑ y, c x y) :=
      Finset.sum_congr rfl (fun x _ => hid x)
    _ = _ := by rw [← Finset.mul_sum]; simp [nsmul_eq_mul]

theorem sw_orbit_witness {X G : Type} [Fintype X] [Fintype G] [Nonempty G]
    (e : G → Equiv.Perm X)
    (ht : ∀ x y : X, ∃ t : Equiv.Perm G, ∀ g, e (t g) x = e g y)
    (c : X → X → ℝ) :
    ∃ g, (∑ x, ∑ y, c x y) ≤ (∑ x, c x (e g x)) * (Fintype.card X : ℝ) := by
  classical
  by_contra! h
  have hlt : (∑ g, (∑ x, c x (e g x)) * (Fintype.card X : ℝ)) <
      ∑ _g : G, ∑ x, ∑ y, c x y :=
    Finset.sum_lt_sum (fun i _ => (h i).le)
      ⟨Classical.arbitrary G, Finset.mem_univ _, h _⟩
  exact hlt.ne (sw_orbit_average e ht c)

theorem sw_opposite_pairs {X : Type} [Fintype X] (a : X → Bool) :
    (∑ x, ∑ y, if a x ≠ a y then (1 : ℝ) else 0) =
      2 * (∑ x, if a x then (1 : ℝ) else 0) *
        ((Fintype.card X : ℝ) - ∑ x, if a x then (1 : ℝ) else 0) := by
  classical
  let w (x : X) : ℝ := if a x then 1 else 0
  let A := ∑ x, w x
  let n : ℝ := Fintype.card X
  have hj (x y : X) : (if a x ≠ a y then (1 : ℝ) else 0) =
      w x + w y - (2 * w x) * w y := by
    cases hx : a x <;> cases hy : a y <;> norm_num [w, hx, hy]
  have hr (x : X) : (∑ y, if a x ≠ a y then (1 : ℝ) else 0) =
      n * w x + A - (2 * w x) * A := by
    simp only [hj, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, A]
  change _ = 2 * A * (n - A)
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change n * A + n * A - 2 * A * A = _
  ring

theorem sw_map_reach {R : Type} [Fintype R] (S T : Finset R) (he : S.card = T.card) :
    ∃ p : Equiv.Perm R, S.map p.toEmbedding = T := by
  classical
  let i : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using he)
  let j : {r : R // r ∉ S} ≃ {r : R // r ∉ T} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun r : R => r ∈ S),
        Fintype.card_subtype_compl (fun r : R => r ∈ T)]
    simp [he])
  let eS := Equiv.sumCompl (fun r : R => r ∈ S)
  let eT := Equiv.sumCompl (fun r : R => r ∈ T)
  let p : Equiv.Perm R := (eS.symm.trans (Equiv.sumCongr i j)).trans eT
  have hp (s : ↥S) : p s.val = (i s).val := by
    change eT ((Equiv.sumCongr i j) (eS.symm (eS (Sum.inl s)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨p, Finset.eq_of_subset_of_card_le ?_ (by simp [he])⟩
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hz
  change p r ∈ T
  rw [show p r = (i ⟨r, hr⟩).val from hp ⟨r, hr⟩]
  exact (i ⟨r, hr⟩).property

abbrev swSlice (R : Type) (h : ℕ) := {S : Finset R // S.card = h}

def swAct {R : Type} {h : ℕ} (p : Equiv.Perm R) : Equiv.Perm (swSlice R h) where
  toFun S := ⟨S.val.map p.toEmbedding, by simpa only [Finset.card_map] using S.property⟩
  invFun S := ⟨S.val.map p.symm.toEmbedding, by simpa only [Finset.card_map] using S.property⟩
  left_inv S := by
    apply Subtype.ext
    ext r
    change r ∈ (S.val.map p.toEmbedding).map p.symm.toEmbedding ↔ r ∈ S.val
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv S := by
    apply Subtype.ext
    ext r
    change r ∈ (S.val.map p.symm.toEmbedding).map p.toEmbedding ↔ r ∈ S.val
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem sw_slice_translates {R : Type} [Fintype R] {h : ℕ} (x y : swSlice R h) :
    ∃ t : Equiv.Perm (Equiv.Perm R), ∀ g, swAct (t g) x = swAct g y := by
  classical
  obtain ⟨p, hp⟩ := sw_map_reach x.val y.val (x.property.trans y.property.symm)
  refine ⟨Equiv.mulRight p, ?_⟩
  intro g
  apply Subtype.ext
  change x.val.map (g * p).toEmbedding = y.val.map g.toEmbedding
  rw [← hp, Finset.map_map] <;> rfl

theorem sw_slice_breaks {R : Type} [Fintype R] {h : ℕ}
    (a : swSlice R h → Bool) (p ε : ℝ)
    (hn : 0 < Fintype.card (swSlice R h))
    (hp : (∑ x, if a x then (1 : ℝ) else 0) = p * (Fintype.card (swSlice R h) : ℝ))
    (hbal : |p - 1/2| ≤ ε) :
    ∃ g : Equiv.Perm R, (1/2 - 2*ε^2) * (Fintype.card (swSlice R h) : ℝ) ≤
      ∑ x, if a x ≠ a (swAct g x) then (1 : ℝ) else 0 := by
  classical
  obtain ⟨g, hg⟩ := sw_orbit_witness (swAct (R := R) (h := h)) sw_slice_translates
    (fun x y => if a x ≠ a y then (1 : ℝ) else 0)
  rw [sw_opposite_pairs a, hp] at hg
  let n : ℝ := Fintype.card (swSlice R h)
  have hN : 0 < n := by
    change (0 : ℝ) < (Fintype.card (swSlice R h) : ℝ)
    exact_mod_cast hn
  have h2 : (1/2 : ℝ) - 2*ε^2 ≤ 2*p*(1-p) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hbal
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
  refine ⟨g, (mul_le_mul_iff_left₀ hN).mp ?_⟩
  calc
    _ ≤ (2*p*(1-p)*n)*n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hN.le) hN.le
    _ = 2*(p*n)*(n-p*n) := by ring
    _ ≤ _ := hg

-- h counts advanced rows among d freely permutable rows. t moves the
-- retained row one bit at a time until it matches an unadvanced row.
theorem sw_threshold_transport {d k N : ℕ} (hsize : d + 1 = 2*k)
    (v : ℕ → ℕ → Bool)
    (front : ∀ h < d, v 0 h ≠ v 0 (h+1) → d-h ≤ k ∧ h+1 ≤ k)
    (side : ∀ t < N, ∀ h < d, v t h ≠ v t (h+1) →
      (v t h ≠ v (t+1) h → d-h+1 ≤ k) ∧
      (v t (h+1) ≠ v (t+1) (h+1) → h+2 ≤ k))
    (extra : ∀ h < d, v N h ≠ v N (h+1) → d-h+1 ≤ k) :
    v 0 0 = v 0 d := by
  have flat (h : ℕ) (hh : h < d) : v 0 h = v 0 (h+1) := by
    by_contra hbad
    obtain ⟨hl, hu⟩ := front h hh hbad
    have persist (t : ℕ) (ht : t ≤ N) : v t h ≠ v t (h+1) := by
      induction t with
      | zero => exact hbad
      | succ t ih =>
        have hlt : t < N := by omega
        have hne := ih hlt.le
        obtain ⟨hL, hU⟩ := side t hlt h hh hne
        have eL : v t h = v (t+1) h := by
          by_contra he
          have := hL he
          omega
        have eU : v t (h+1) = v (t+1) (h+1) := by
          by_contra he
          have := hU he
          omega
        exact fun he => hne (eL.trans (he.trans eU.symm))
    have := extra h hh (persist N le_rfl)
    omega
  have chain (i : ℕ) (hi : i ≤ d) : v 0 0 = v 0 i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (flat i (by omega))
  exact chain d le_rfl
```
