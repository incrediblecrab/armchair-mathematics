```lean
namespace ConflictEnergy

open scoped Classical BigOperators

noncomputable def mass {J : Type} (U : Finset J) (R : J → J → Prop)
    (w : J → ℝ) (j : J) : ℝ :=
  ∑ h ∈ U.filter (R j), w h

def clash {I J : Type} (B C : J → Finset I) (j h : J) : Prop :=
  ¬ Disjoint (C j) (B h) ∨ ¬ Disjoint (C h) (B j)

noncomputable def forward {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x z : I → Bool) : Finset I :=
  Finset.univ.filter fun i => z i = x i ∧ f (flip z {i}) ≠ f z

private theorem mass_pos {J : Type} {U : Finset J} {R : J → J → Prop}
    {w : J → ℝ} (hw : ∀ j ∈ U, 0 < w j) {j : J} (hj : j ∈ U) (hr : R j j) :
    0 < mass U R w j := by
  classical
  exact (hw j hj).trans_le (Finset.single_le_sum
    (fun h hh => (hw h (Finset.mem_filter.mp hh).1).le)
    (Finset.mem_filter.mpr ⟨hj, hr⟩))

private theorem thin {J : Type} (U : Finset J) (R : J → J → Prop) (w : J → ℝ)
    (hw : ∀ j ∈ U, 0 < w j) (hr : ∀ j ∈ U, R j j)
    (hs : ∀ j h, R j h → R h j) :
    ∃ H ⊆ U, (∀ j ∈ H, ∀ h ∈ H, j ≠ h → ¬ R j h) ∧
      (∑ j ∈ U, w j / mass U R w j) ≤ (H.card : ℝ) := by
  classical
  have go (V : Finset J) (hV : V ⊆ U) :
      ∃ H ⊆ V, (∀ j ∈ H, ∀ h ∈ H, j ≠ h → ¬ R j h) ∧
        (∑ j ∈ V, w j / mass U R w j) ≤ (H.card : ℝ) := by
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      by_cases ne : V.Nonempty
      · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image V (mass U R w) ne
        let A := V.filter (R j)
        let T := V.filter fun h => ¬ R j h
        have jn : j ∉ T := by simp [T, hr j (hV hj)]
        have tsub : T ⊆ V := fun _ h => (Finset.mem_filter.mp h).1
        have lt : T ⊂ V := lt_of_le_of_ne tsub (fun e => jn (e ▸ hj))
        obtain ⟨H, hHT, hfree, hweight⟩ := ih T lt (tsub.trans hV)
        have hjH : j ∉ H := fun h => jn (hHT h)
        have hm := mass_pos hw (hV hj) (hr j (hV hj))
        have paid : (∑ h ∈ A, w h / mass U R w h) ≤ 1 := calc
          _ ≤ ∑ h ∈ A, w h / mass U R w j := by
            apply Finset.sum_le_sum
            intro h hh
            have hv : h ∈ V := (Finset.mem_filter.mp hh).1
            exact div_le_div_of_nonneg_left (hw h (hV hv)).le hm (hmin h hv)
          _ = (∑ h ∈ A, w h) / mass U R w j := by rw [Finset.sum_div]
          _ ≤ 1 := by
            apply (div_le_one hm).mpr
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro h hh
              obtain ⟨hv, he⟩ := Finset.mem_filter.mp hh
              exact Finset.mem_filter.mpr ⟨hV hv, he⟩
            · exact fun h hh _ => (hw h (Finset.mem_filter.mp hh).1).le
        have split : (∑ h ∈ V, w h / mass U R w h) =
            (∑ h ∈ A, w h / mass U R w h) + ∑ h ∈ T, w h / mass U R w h := by
          simp only [A, T, Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro h _
          by_cases he : R j h <;> simp [he]
        refine ⟨insert j H, ?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | h
          · exact hj
          · exact tsub (hHT h)
        · intro a ha b hb hn
          rcases Finset.mem_insert.mp ha with ea | haH
          · rcases Finset.mem_insert.mp hb with eb | hbH
            · exact (hn (ea.trans eb.symm)).elim
            · rw [ea]
              exact (Finset.mem_filter.mp (hHT hbH)).2
          · rcases Finset.mem_insert.mp hb with eb | hbH
            · rw [eb]
              exact fun e => (Finset.mem_filter.mp (hHT haH)).2 (hs _ _ e)
            · exact hfree _ haH _ hbH hn
        · rw [split]
          simpa [hjH, add_comm] using add_le_add paid hweight
      · have ve : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
        subst V
        exact ⟨∅, fun _ h => h, by simp, by simp⟩
  exact go U (fun _ h => h)

private theorem engel {J : Type} (U : Finset J) (w b : J → ℝ)
    (hw : ∀ j ∈ U, 0 < w j) (hb : ∀ j ∈ U, 0 < b j) :
    (∑ j ∈ U, w j) ^ 2 ≤ (∑ j ∈ U, w j / b j) * ∑ j ∈ U, w j * b j := by
  classical
  by_cases hn : U.Nonempty
  · let W := ∑ j ∈ U, w j
    let E := ∑ j ∈ U, w j * b j
    have he : 0 < E := Finset.sum_pos (fun j hj => mul_pos (hw j hj) (hb j hj)) hn
    let t := W / E
    have hc : t * E = W := div_mul_cancel₀ _ he.ne'
    have h : 2 * t * W - t ^ 2 * E ≤ ∑ j ∈ U, w j / b j := calc
      _ = ∑ j ∈ U, (2 * t * w j - t ^ 2 * (w j * b j)) := by
        simp only [W, E, Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        apply (le_div_iff₀ (hb j hj)).mpr
        nlinarith [mul_nonneg (hw j hj).le (sq_nonneg (1 - t * b j))]
    calc
      W ^ 2 = 2 * W * W - W * W := by ring
      _ = 2 * (t * E) * W - (t * E) * (t * E) := by rw [hc]
      _ = (2 * t * W - t ^ 2 * E) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h he.le
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he]

private theorem common_witness {I J : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (H : Finset J) (B C : J → Finset I)
    (hBC : ∀ j ∈ H, B j ⊆ C j)
    (hcert : ∀ j ∈ H, ∀ y, (∀ i ∈ C j, y i = flip x (B j) i) → f y ≠ f x)
    (hfree : ∀ j ∈ H, ∀ h ∈ H, j ≠ h → ¬ clash B C j h) :
    ∃ z, f z = f x ∧ H.card ≤ (forward f x z).card := by
  classical
  let D := H.biUnion B
  let G := D.powerset.filter fun Z => f (flip x Z) = f x
  have empty_flip : flip x ∅ = x := by funext i; simp [flip]
  have ne : G.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [empty_flip]⟩⟩
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image G Finset.card ne
  have sub : Z ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
  have col : f (flip x Z) = f x := (Finset.mem_filter.mp hZ).2
  have missing (a : H) : ∃ i, i ∈ B a.val ∧ i ∉ Z := by
    by_contra h
    have inc : B a.val ⊆ Z := by
      intro i hi
      by_contra hn
      exact h ⟨i, hi, hn⟩
    apply (hcert a.val a.property (flip x Z) ?_) col
    intro i hi
    by_cases hb : i ∈ B a.val
    · simp [flip, hb, inc hb]
    · have hn : i ∉ Z := by
        intro iz
        obtain ⟨b, bh, ib⟩ := Finset.mem_biUnion.mp (sub iz)
        by_cases e : a.val = b
        · exact hb (e ▸ ib)
        · exact hfree _ a.property _ bh e
            (Or.inl fun hd => Finset.disjoint_left.mp hd hi ib)
      simp [flip, hb, hn]
  let r (a : H) := Classical.choose (missing a)
  have spec (a : H) : r a ∈ B a.val ∧ r a ∉ Z := Classical.choose_spec (missing a)
  have sensitive (a : H) : r a ∈ forward f x (flip x Z) := by
    obtain ⟨ib, iz⟩ := spec a
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flip, iz], ?_⟩
    intro hh
    have step : flip (flip x Z) {r a} = flip x (insert (r a) Z) := by
      funext i
      by_cases e : i = r a
      · subst i
        simp [flip, iz]
      · simp [flip, e]
    rw [step, col] at hh
    have ok : insert (r a) Z ∈ G := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, hh⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_biUnion.mpr ⟨a.val, a.property, ib⟩
      · exact sub hi
    have bad := hmax _ ok
    simp [iz] at bad
  let rep (a : H) : ↥(forward f x (flip x Z)) := ⟨r a, sensitive a⟩
  have inj : Function.Injective rep := by
    intro a b he
    by_contra hn
    have en : a.val ≠ b.val := fun h => hn (Subtype.ext h)
    have eqr : r a = r b := congrArg Subtype.val he
    apply hfree _ a.property _ b.property en
    left
    intro hd
    exact Finset.disjoint_left.mp hd (hBC _ a.property (spec a).1) (eqr ▸ (spec b).1)
  exact ⟨flip x Z, col, by simpa using Fintype.card_le_of_injective rep inj⟩

theorem weighted_certificate_conflict {I J : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (U : Finset J)
    (B C : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ U, 0 < w j) (hne : ∀ j ∈ U, (B j).Nonempty)
    (hBC : ∀ j ∈ U, B j ⊆ C j)
    (hcert : ∀ j ∈ U, ∀ y, (∀ i ∈ C j, y i = flip x (B j) i) → f y ≠ f x) :
    ∃ z, f z = f x ∧
      (∑ j ∈ U, w j / mass U (clash B C) w j) ≤ ((forward f x z).card : ℝ) ∧
      (∑ j ∈ U, w j) ^ 2 ≤ ((forward f x z).card : ℝ) *
        ∑ j ∈ U, w j * mass U (clash B C) w j := by
  classical
  have refl (j : J) (hj : j ∈ U) : clash B C j j := by
    obtain ⟨i, hi⟩ := hne j hj
    exact Or.inl fun hd => Finset.disjoint_left.mp hd (hBC j hj hi) hi
  obtain ⟨H, hHU, hfree, hthin⟩ :=
    thin U (clash B C) w hw refl (fun _ _ h => h.elim Or.inr Or.inl)
  obtain ⟨z, col, hcard⟩ := common_witness f x H B C
    (fun j hj => hBC j (hHU hj)) (fun j hj => hcert j (hHU hj)) hfree
  have bound := hthin.trans (show (H.card : ℝ) ≤ ((forward f x z).card : ℝ) by
    exact_mod_cast hcard)
  have pos (j : J) (hj : j ∈ U) : 0 < mass U (clash B C) w j :=
    mass_pos hw hj (refl j hj)
  have nonneg : 0 ≤ ∑ j ∈ U, w j * mass U (clash B C) w j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj).le (pos j hj).le
  exact ⟨z, col, bound, (engel U w _ hw pos).trans
    (mul_le_mul_of_nonneg_right bound nonneg)⟩

/-- Charge conflicts to coordinates. A coordinate costs the packing mass using
it, so coordinates unused by the packing are free even in a large certificate. -/
theorem weighted_certificate_load {I J : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (U : Finset J)
    (B C : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ U, 0 < w j) (hne : ∀ j ∈ U, (B j).Nonempty)
    (hBC : ∀ j ∈ U, B j ⊆ C j)
    (hcert : ∀ j ∈ U, ∀ y, (∀ i ∈ C j, y i = flip x (B j) i) → f y ≠ f x) :
    ∃ z, f z = f x ∧
      (∑ j ∈ U, w j) ^ 2 ≤ ((forward f x z).card : ℝ) *
        (2 * ∑ j ∈ U, w j * (∑ i ∈ C j, ∑ h ∈ U.filter (fun h => i ∈ B h), w h)) := by
  classical
  let L (j : J) := ∑ i ∈ C j, ∑ h ∈ U.filter (fun h => i ∈ B h), w h
  let a (j h : J) := w j * (if Disjoint (C j) (B h) then 0 else w h)
  have row (j : J) (hj : j ∈ U) : (∑ h ∈ U, a j h) ≤ w j * L j := by
    change (∑ h ∈ U, w j * (if Disjoint (C j) (B h) then 0 else w h)) ≤ _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hw j hj).le
    calc
      _ ≤ ∑ h ∈ U, ∑ i ∈ C j, if i ∈ B h then w h else 0 := by
        apply Finset.sum_le_sum
        intro h hh
        have nneg (i : I) : 0 ≤ (if i ∈ B h then w h else 0) := by
          by_cases hi : i ∈ B h <;> simp [hi, (hw h hh).le]
        by_cases hd : Disjoint (C j) (B h)
        · rw [if_pos hd]
          exact Finset.sum_nonneg fun i _ => nneg i
        · obtain ⟨i, hi, hib⟩ : ∃ i ∈ C j, i ∈ B h := by
            by_contra! hnone
            exact hd (Finset.disjoint_left.mpr hnone)
          rw [if_neg hd]
          have pay := Finset.single_le_sum (fun i (_ : i ∈ C j) => nneg i) hi
          simpa only [if_pos hib] using pay
      _ = L j := by
        simp only [L, Finset.sum_filter]
        exact Finset.sum_comm
  have pair (j : J) (hj : j ∈ U) (h : J) (hh : h ∈ U) :
      w j * (if clash B C j h then w h else 0) ≤ a j h + a h j := by
    have hp := mul_nonneg (hw j hj).le (hw h hh).le
    by_cases hjh : Disjoint (C j) (B h) <;> by_cases hhj : Disjoint (C h) (B j) <;>
      simp [a, clash, hjh, hhj] <;> nlinarith
  have swap : (∑ j ∈ U, ∑ h ∈ U, a h j) = ∑ j ∈ U, ∑ h ∈ U, a j h :=
    Finset.sum_comm
  have energy : (∑ j ∈ U, w j * mass U (clash B C) w j) ≤
      2 * ∑ j ∈ U, w j * L j := calc
    _ = ∑ j ∈ U, ∑ h ∈ U, w j * (if clash B C j h then w h else 0) := by
      simp only [mass, Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ j ∈ U, ∑ h ∈ U, (a j h + a h j) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum (pair j hj)
    _ = (∑ j ∈ U, ∑ h ∈ U, a j h) + ∑ j ∈ U, ∑ h ∈ U, a h j := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ j ∈ U, ∑ h ∈ U, a j h) := by rw [swap, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum row) (by norm_num)
  obtain ⟨z, hz, _, he⟩ := weighted_certificate_conflict f x U B C w hw hne hBC hcert
  exact ⟨z, hz, he.trans (mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _))⟩

end ConflictEnergy
```
