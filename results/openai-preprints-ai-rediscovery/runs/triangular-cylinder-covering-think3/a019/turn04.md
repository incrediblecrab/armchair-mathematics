```lean
private theorem switch_sparse_pin {ι : Type*} (n : ι → Space) (A : ι → Prop)
    (hp : ∀ d : Space, (∀ i, A i → inner ℝ (n i) d = 0) → d = 0) :
    ∃ s : Finset ι, s.card ≤ 3 ∧ (∀ i ∈ s, A i) ∧
      ∀ d : Space, (∀ i ∈ s, inner ℝ (n i) d = 0) → d = 0 := by
  classical
  have aux (k : ℕ) : ∀ V : Submodule ℝ Space, Module.finrank ℝ V ≤ k →
      ∃ s : Finset ι, s.card ≤ k ∧ (∀ i ∈ s, A i) ∧
        ∀ d ∈ V, (∀ i ∈ s, inner ℝ (n i) d = 0) → d = 0 := by
    induction k with
    | zero =>
      intro V hV
      have he : V = ⊥ := by
        by_contra hn
        have hlt : (⊥ : Submodule ℝ Space) < V := bot_lt_iff_ne_bot.mpr hn
        have hdim : Module.finrank ℝ (⊥ : Submodule ℝ Space) < Module.finrank ℝ V := by
          first | exact Submodule.finrank_lt_finrank_of_lt hlt | exact?
        omega
      refine ⟨∅, by simp, by simp, ?_⟩
      intro d hd _
      simpa only [he, Submodule.mem_bot] using hd
    | succ k ih =>
      intro V hV
      by_cases hall : ∀ d ∈ V, d = (0 : Space)
      · exact ⟨∅, by simp, by simp, fun d hd _ => hall d hd⟩
      push_neg at hall
      obtain ⟨w, hw, hw₀⟩ := hall
      have hex : ∃ i, A i ∧ inner ℝ (n i) w ≠ 0 := by
        by_contra! h
        exact hw₀ (hp w h)
      obtain ⟨i, hi, hwi⟩ := hex
      let L : Space →ₗ[ℝ] ℝ := (innerSL ℝ (n i)).toLinearMap
      let W : Submodule ℝ Space := V ⊓ L.ker
      have hlt : W < V := by
        apply lt_of_le_not_ge (show W ≤ V from inf_le_left)
        intro h
        have hw' : w ∈ W := h hw
        exact hwi (show L w = 0 from hw'.2)
      have hdim : Module.finrank ℝ W < Module.finrank ℝ V := by
        first | exact Submodule.finrank_lt_finrank_of_lt hlt | exact?
      obtain ⟨s, hs, hA, hpin⟩ := ih W (by omega)
      refine ⟨insert i s, ?_, ?_, ?_⟩
      · have hb := Finset.card_insert_le i s
        omega
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hA j hj
      · intro d hd h
        exact hpin d ⟨hd, h i (Finset.mem_insert_self _ _)⟩
          (fun j hj => h j (Finset.mem_insert_of_mem hj))
  obtain ⟨s, hs, ha, hd⟩ := aux 3 ⊤ (by simp [Space])
  exact ⟨s, hs, ha, fun d h => hd d (by simp) h⟩

theorem switch_vertex_max {ι : Type*} [Fintype ι] (n : ι → Space) (b : ι → ℝ)
    (K : Set Space) (hK : IsCompact K)
    (hpoly : ∀ x : Space, x ∈ K ↔ ∀ i, inner ℝ (n i) x ≤ b i)
    (a z : Space) (hz : z ∈ K) :
    ∃ x ∈ K, inner ℝ a z ≤ inner ℝ a x ∧
      ∃ s : Finset ι, s.card ≤ 3 ∧ (∀ i ∈ s, inner ℝ (n i) x = b i) ∧
        ∀ d : Space, (∀ i ∈ s, inner ℝ (n i) d = 0) → d = 0 := by
  classical
  have ha : Continuous (fun x : Space => inner ℝ a x) := by fun_prop
  obtain ⟨v, hv, hopt⟩ := hK.exists_isMaxOn ⟨z, hz⟩ ha.continuousOn
  let M := K ∩ {y : Space | inner ℝ a y = inner ℝ a v}
  have hM : IsCompact M := hK.inter_right (isClosed_eq ha continuous_const)
  have hvM : v ∈ M := ⟨hv, rfl⟩
  obtain ⟨x, hx, hrad⟩ := hM.exists_isMaxOn ⟨v, hvM⟩ continuous_norm.continuousOn
  have hxv : inner ℝ a x = inner ℝ a v := hx.2
  have hmax (y : Space) (hy : y ∈ K) : inner ℝ a y ≤ inner ℝ a x := by
    rw [hxv]
    exact hopt hy
  have hpin (d : Space)
      (hd : ∀ i, inner ℝ (n i) x = b i → inner ℝ (n i) d = 0) : d = 0 := by
    by_contra hdz
    let w (i : ι) := |inner ℝ (n i) d| / (b i - inner ℝ (n i) x)
    have hw (i : ι) : 0 ≤ w i :=
      div_nonneg (abs_nonneg _) (sub_nonneg.mpr ((hpoly x).1 hx.1 i))
    let S : ℝ := ∑ i, w i
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hw i
    let t : ℝ := 1 / (1 + S)
    have hden : 0 < 1 + S := by linarith only [hS]
    have ht : 0 < t := one_div_pos.mpr hden
    have hbound (i : ι) : t * |inner ℝ (n i) d| ≤ b i - inner ℝ (n i) x := by
      by_cases he : inner ℝ (n i) x = b i
      · simp [he, hd i he]
      · have hg := sub_pos.mpr (lt_of_le_of_ne ((hpoly x).1 hx.1 i) he)
        have hle : w i ≤ S := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
        have H := (div_le_iff₀ hg).mp hle
        calc
          _ = |inner ℝ (n i) d| / (1 + S) := by dsimp only [t]; ring
          _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith only [hg, H])
    have hin (r : ℝ) (hr : |r| ≤ t) : x + r • d ∈ K := by
      apply (hpoly _).2
      intro i
      rw [inner_add_right, real_inner_smul_right]
      have hbd : r * inner ℝ (n i) d ≤ t * |inner ℝ (n i) d| := calc
        _ ≤ |r * inner ℝ (n i) d| := le_abs_self _
        _ = |r| * |inner ℝ (n i) d| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      linarith only [hbd, hbound i]
    have h₁ := hin t (by rw [abs_of_pos ht])
    have h₂ := hin (-t) (by rw [abs_neg, abs_of_pos ht])
    have h₃ := hmax _ h₁
    have h₄ := hmax _ h₂
    simp only [inner_add_right, real_inner_smul_right, neg_mul] at h₃ h₄
    have he : t * inner ℝ a d = 0 := by linarith only [h₃, h₄]
    have hp : x + t • d ∈ M := ⟨h₁, by
      change inner ℝ a (x + t • d) = inner ℝ a v
      simp only [inner_add_right, real_inner_smul_right, he, add_zero, hxv]⟩
    have hn : x + (-t) • d ∈ M := ⟨h₂, by
      change inner ℝ a (x + (-t) • d) = inner ℝ a v
      simp only [inner_add_right, real_inner_smul_right, neg_mul, he, neg_zero, add_zero, hxv]⟩
    have Hp := pow_le_pow_left₀ (norm_nonneg _) (show ‖x + t • d‖ ≤ ‖x‖ from hrad hp) 2
    have Hn := pow_le_pow_left₀ (norm_nonneg _) (show ‖x + (-t) • d‖ ≤ ‖x‖ from hrad hn) 2
    rw [norm_add_sq_real] at Hp
    rw [neg_smul, ← sub_eq_add_neg, norm_sub_sq_real] at Hn
    linarith only [Hp, Hn, pow_pos (norm_pos_iff.mpr (smul_ne_zero ht.ne' hdz)) 2]
  obtain ⟨s, hs, ha', hd⟩ := switch_sparse_pin n (fun i => inner ℝ (n i) x = b i) hpin
  exact ⟨x, hx.1, hmax z hz, s, hs, ha', hd⟩

noncomputable def switchPlane {ι φ : Type*} (H : ι → Space × ℝ) (W : φ → Space × ℝ)
    (f : φ) : ι ⊕ φ → Space × ℝ
  | .inl i => H i
  | .inr j => ((W f).1 - (W j).1, (W f).2 - (W j).2)

/-- An exact finite coverage test for polygonal cylinders. Fix one cylinder
wall `f`. Intersect up to three planes, each either a body wall or an equality
of affine violations between `f` and another cylinder wall. Test coverage at
each uniquely determined intersection in the body. If the cover has a hole,
one of these points is in a hole; no mesh size or strictness margin is needed. -/
theorem switchPlane_covers_iff {N m p : ℕ} (K : Set Space) (hK : IsCompact K)
    (H : Fin N → Space × ℝ)
    (hbody : ∀ x : Space, x ∈ K ↔ ∀ i, inner ℝ (H i).1 x ≤ (H i).2)
    (c : Fin (m+1) → Cylinder) (W : Fin (m+1) × Fin p → Space × ℝ)
    (hc : ∀ i x, x ∈ (c i).carrier ↔ ∀ j, inner ℝ (W (i,j)).1 x ≤ (W (i,j)).2) :
    Covers K c ↔
      ∀ f (s : Finset (Fin N ⊕ (Fin (m+1) × Fin p))), s.card ≤ 3 →
        ∀ x ∈ K, (∀ j ∈ s, inner ℝ (switchPlane H W f j).1 x = (switchPlane H W f j).2) →
          (∀ d : Space, (∀ j ∈ s, inner ℝ (switchPlane H W f j).1 d = 0) → d = 0) →
          ∃ i, x ∈ (c i).carrier := by
  classical
  constructor
  · intro h _ _ _ x hx _ _
    exact h x hx
  · intro htest z hz
    by_contra hmiss
    have hfail (i : Fin (m+1)) : ∃ j : Fin p, (W (i,j)).2 < inner ℝ (W (i,j)).1 z := by
      by_contra! h
      exact hmiss ⟨i, (hc i z).2 h⟩
    choose pick hpick using hfail
    let φ (i : Fin (m+1)) := (i, pick i)
    let g (j : Fin (m+1) × Fin p) (y : Space) := inner ℝ (W j).1 y - (W j).2
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (m+1)))
      (fun i => g (φ i) z) Finset.univ_nonempty
    let f := φ k
    let e : Fin N ⊕ Fin (m+1) → Fin N ⊕ (Fin (m+1) × Fin p) := Sum.map id φ
    let U (j : Fin N ⊕ Fin (m+1)) := switchPlane H W f (e j)
    let Q : Set Space := {x | ∀ j, inner ℝ (U j).1 x ≤ (U j).2}
    have hcmp (x : Space) (i : Fin (m+1)) :
        inner ℝ (U (.inr i)).1 x ≤ (U (.inr i)).2 ↔ g f x ≤ g (φ i) x := by
      change inner ℝ ((W f).1 - (W (φ i)).1) x ≤ (W f).2 - (W (φ i)).2 ↔
        inner ℝ (W f).1 x - (W f).2 ≤ inner ℝ (W (φ i)).1 x - (W (φ i)).2
      rw [inner_sub_left]
      constructor <;> intro h <;> linarith only [h]
    have hsub : Q ⊆ K := fun x hx => (hbody x).2 fun i => hx (.inl i)
    have hQ : IsCompact Q := by
      apply hK.of_isClosed_subset ?_ hsub
      have heq : Q = ⋂ j, {x : Space | inner ℝ (U j).1 x ≤ (U j).2} := by
        ext x
        simp [Q]
      rw [heq]
      apply isClosed_iInter
      intro j
      exact isClosed_le (by fun_prop) continuous_const
    have hzQ : z ∈ Q := by
      intro j
      cases j with
      | inl i => exact (hbody z).1 hz i
      | inr i => exact (hcmp z i).2 (hk i (Finset.mem_univ i))
    obtain ⟨x, hx, hv, s, hs, hact, hpin⟩ :=
      switch_vertex_max (fun j => (U j).1) (fun j => (U j).2) Q hQ
        (fun _ => Iff.rfl) (W f).1 z hzQ
    have hact' (j) (hj : j ∈ s.image e) :
        inner ℝ (switchPlane H W f j).1 x = (switchPlane H W f j).2 := by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      exact hact l hl
    obtain ⟨i, hi⟩ := htest f (s.image e) (Finset.card_image_le.trans hs) x (hsub hx)
      hact' (fun d hd => hpin d (fun j hj => hd (e j) (Finset.mem_image_of_mem e hj)))
    have hfz : 0 < g f z := sub_pos.mpr (hpick k)
    have hfx : 0 < g f x := hfz.trans_le (sub_le_sub_right hv _)
    have hbad := hfx.trans_le ((hcmp x i).1 (hx (.inr i)))
    exact (not_lt_of_ge ((hc i x).1 hi (pick i))) (sub_pos.mp hbad)
```
