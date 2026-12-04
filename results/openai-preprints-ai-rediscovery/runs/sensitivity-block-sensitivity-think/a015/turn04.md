```lean
namespace BiasedFace

variable {I : Type} [DecidableEq I]

private def density (p : ℝ) : List I → (Finset I → Bool) → ℝ
  | [], g => if g ∅ = true then 1 else 0
  | i :: L, g =>
    (1 - p) * density p L g + p * density p L (fun X => g (insert i X))

private def Live (T : Finset I) (g : Finset I → Bool) : Prop :=
  ∃ X ⊆ T, g X = true

private theorem dead {T : Finset I} {g : Finset I → Bool} (h : ¬ Live T g)
    {X : Finset I} (hx : X ⊆ T) : g X = false := by
  cases e : g X with
  | false => rfl
  | true => exact (h ⟨X, hx, e⟩).elim

private theorem split_live {T : Finset I} {i : I} {g : Finset I → Bool}
    (h : Live (insert i T) g) : Live T g ∨ Live T (fun X => g (insert i X)) := by
  obtain ⟨X, hX, hx⟩ := h
  by_cases hi : i ∈ X
  · refine Or.inr ⟨X.erase i, ?_, ?_⟩
    · intro k hk
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hk
      exact (Finset.mem_insert.mp (hX hm)).resolve_left hne
    · simpa only [Finset.insert_erase hi] using hx
  · refine Or.inl ⟨X, ?_, hx⟩
    intro k hk
    exact (Finset.mem_insert.mp (hX hk)).resolve_left (fun e => hi (e ▸ hk))

private structure Star (T : Finset I) (g : Finset I → Bool)
    (X A D : Finset I) : Prop where
  inside : X ⊆ T
  coords : A ⊆ T
  hit : g X = true
  adds : ∀ k ∈ A, k ∉ X ∧ g (insert k X) = false
  dels : ∀ k ∈ D, k ∈ X ∧ g (X.erase k) = false

private theorem leftStar {T X A D : Finset I} {g : Finset I → Bool}
    (i : I) (h : Star T g X A D) : Star (insert i T) g X A D :=
  ⟨h.inside.trans (Finset.subset_insert _ _), h.coords.trans (Finset.subset_insert _ _),
    h.hit, h.adds, h.dels⟩

private theorem rightStar {T X A D : Finset I} {i : I} {g : Finset I → Bool}
    (hi : i ∉ T) (h : Star T (fun Y => g (insert i Y)) X A D) :
    Star (insert i T) g (insert i X) A D := by
  refine ⟨Finset.insert_subset_insert i h.inside,
    h.coords.trans (Finset.subset_insert _ _), h.hit, ?_, ?_⟩
  · intro k hk
    have hki : k ≠ i := fun e => hi (e ▸ h.coords hk)
    obtain ⟨hout, hz⟩ := h.adds k hk
    refine ⟨by simpa [hki] using hout, ?_⟩
    rw [Finset.insert_comm k i]
    exact hz
  · intro k hk
    obtain ⟨hm, hz⟩ := h.dels k hk
    have hik : i ≠ k := fun e => hi (e ▸ h.inside hm)
    have ee : (insert i X).erase k = insert i (X.erase k) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [hik]
      · simp [hj]
    exact ⟨Finset.mem_insert_of_mem hm, ee ▸ hz⟩

private theorem density_nonneg (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (L : List I) :
    ∀ g, 0 ≤ density p L g := by
  induction L with
  | nil =>
    intro g
    simp only [density]
    split <;> norm_num
  | cons i L ih =>
    intro g
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (ih _)) (mul_nonneg hp (ih _))

private theorem trace (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (L : List I) :
    ∀ g : Finset I → Bool, L.Nodup → Live L.toFinset g →
      ∃ X A D, Star L.toFinset g X A D ∧
        (1 - p) ^ A.card * p ^ D.card ≤ density p L g := by
  induction L with
  | nil =>
    intro g _ ⟨X, hX, hx⟩
    have he : X = ∅ := by simpa using hX
    subst X
    refine ⟨∅, ∅, ∅, ⟨by simp, by simp, hx, by simp, by simp⟩, ?_⟩
    simp [density, hx]
  | cons i L ih =>
    intro g hn hLive
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
    have hi : i ∉ L.toFinset := by simpa using hnot
    let r := fun X : Finset I => g (insert i X)
    simp only [List.toFinset_cons] at hLive ⊢
    change ∃ X A D, Star (insert i L.toFinset) g X A D ∧
      (1-p)^A.card * p^D.card ≤ (1-p)*density p L g + p*density p L r
    have hnp := sub_nonneg.mpr hp'
    by_cases hL : Live L.toFinset g
    · obtain ⟨X,A,D,st,bd⟩ := ih g hn' hL
      by_cases hR : Live L.toFinset r
      · by_cases cmp : density p L g ≤ density p L r
        · refine ⟨X,A,D,leftStar i st,bd.trans ?_⟩
          nlinarith only [mul_nonneg hp (sub_nonneg.mpr cmp)]
        · obtain ⟨Y,E,F,sr,br⟩ := ih r hn' hR
          refine ⟨insert i Y,E,F,rightStar hi sr,br.trans ?_⟩
          nlinarith only [mul_nonneg hnp (sub_nonneg.mpr (le_of_not_ge cmp))]
      · have si := leftStar i st
        have hia : i ∉ A := fun h => hi (st.coords h)
        have hix : i ∉ X := fun h => hi (st.inside h)
        refine ⟨X,insert i A,D,⟨si.inside,Finset.insert_subset_insert i st.coords,
          st.hit,?_,st.dels⟩,?_⟩
        · intro k hk
          rcases Finset.mem_insert.mp hk with e | e
          · subst k; exact ⟨hix, dead hR st.inside⟩
          · exact st.adds k e
        · have e : (insert i A).card = A.card + 1 := by simp [hia]
          rw [e, pow_succ]
          calc
            _ = (1-p) * ((1-p)^A.card * p^D.card) := by ring
            _ ≤ (1-p)*density p L g := mul_le_mul_of_nonneg_left bd hnp
            _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hp (density_nonneg p hp hp' L r))
    · have hR : Live L.toFinset r := (split_live hLive).resolve_left hL
      obtain ⟨X,A,D,st,bd⟩ := ih r hn' hR
      have si : Star (insert i L.toFinset) g (insert i X) A D := rightStar hi st
      have hix : i ∉ X := fun h => hi (st.inside h)
      have hid : i ∉ D := fun h => hix (st.dels i h).1
      refine ⟨insert i X,A,insert i D,⟨si.inside,si.coords,si.hit,si.adds,?_⟩,?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with e | e
        · subst k
          exact ⟨Finset.mem_insert_self _ _, by simpa [hix] using dead hL st.inside⟩
        · exact si.dels k e
      · have e : (insert i D).card = D.card + 1 := by simp [hid]
        rw [e, pow_succ]
        calc
          _ = p * ((1-p)^A.card * p^D.card) := by ring
          _ ≤ p*density p L r := mul_le_mul_of_nonneg_left bd hp
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hnp (density_nonneg p hp hp' L g))

private theorem total_density {J : Type} (E : Finset J)
    (p s : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (L : List I) :
    ∀ g : J → Finset I → Bool,
      (∀ X ⊆ L.toFinset, (∑ j ∈ E, if g j X = true then (1 : ℝ) else 0) ≤ s) →
      (∑ j ∈ E, density p L (g j)) ≤ s := by
  induction L with
  | nil =>
    intro g h
    exact h ∅ (by simp)
  | cons i L ih =>
    intro g h
    simp only [List.toFinset_cons] at h
    have l := ih g (fun X hx => h X (hx.trans (Finset.subset_insert _ _)))
    have r := ih (fun j X => g j (insert i X))
      (fun X hx => h (insert i X) (Finset.insert_subset_insert _ hx))
    simp only [density, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      _ ≤ (1-p)*s + p*s := add_le_add
        (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hp')) (mul_le_mul_of_nonneg_left r hp)
      _ = s := by ring

def up [Fintype I] (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) ≠ f X

def down (f : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => f (X.erase i) ≠ f X

/-- Each direction outside a maximal rejecting face gives a nonempty accepting
slice. The slice has already spent one sensitive deletion to enter the face. -/
theorem certificate_of_bias [Fintype I] (f : Finset I → Bool)
    {p q c t : ℝ} {b : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (up f X).card ≤ b)
    (h1 : ∀ X, f X = true →
      ((up f X).card : ℝ) + q * ((down f X).card : ℝ) ≤ t)
    (price : ∀ a d : ℕ, (a : ℝ) + q * ((d : ℝ) + 1) ≤ t →
      c ≤ (1-p)^a * p^d) :
    ∃ H : Finset I, (H.card : ℝ) * c ≤ b ∧
      ∀ X, f X = true → (H ∩ X).Nonempty := by
  classical
  let Q := Finset.univ.filter fun T : Finset I => ∀ X ⊆ T, f X = false
  have e0 : ∅ ∈ Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro X hx
    have e : X = ∅ := by simpa using hx
    simpa [e] using hroot
  obtain ⟨M, hm, hmax⟩ := Q.exists_max_image (fun T => T.card) ⟨∅,e0⟩
  have flat : ∀ X ⊆ M, f X = false := (Finset.mem_filter.mp hm).2
  let H := Finset.univ \ M
  let L := M.toList
  have el : L.toFinset = M := by ext k; simp [L]
  have hn : L.Nodup := M.nodup_toList
  let g (i : I) (X : Finset I) := f (insert i X)
  have lower (i : I) (hi : i ∈ H) : c ≤ density p L (g i) := by
    have hout : i ∉ M := (Finset.mem_sdiff.mp hi).2
    have live : Live L.toFinset (g i) := by
      rw [el]
      by_contra he
      have nope : ¬ Live (insert i M) f := fun hh =>
        (split_live hh).elim (fun ⟨X,hx,e⟩ => by simp [flat X hx] at e) he
      have hQ : insert i M ∈ Q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx => dead nope hx⟩
      have bad := hmax (insert i M) hQ
      simp [hout] at bad
    obtain ⟨X,A,D,st,bd⟩ := trace p hp hp' L (g i) hn live
    have hx : X ⊆ M := el ▸ st.inside
    have hix : i ∉ X := fun e => hout (hx e)
    have hid : i ∉ D := fun e => hix (st.dels i e).1
    have sy : f (insert i X) = true := st.hit
    have aux : Star (insert i L.toFinset) f (insert i X) A D :=
      rightStar (by simpa only [el] using hout) st
    have suba : A ⊆ up f (insert i X) := by
      intro k hk
      obtain ⟨outside, no⟩ := aux.adds k hk
      have edge : f (insert k (insert i X)) ≠ f (insert i X) := by simp [no, sy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, outside, edge⟩
    have subd : insert i D ⊆ down f (insert i X) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with e | e
      · subst k; simp [down, hix, flat X hx, sy]
      · obtain ⟨inside, no⟩ := aux.dels k e
        simp [down, inside, no, sy]
    have au : (A.card : ℝ) ≤ (up f (insert i X)).card := by
      exact_mod_cast Finset.card_le_card suba
    have dn : (D.card : ℝ) + 1 ≤ (down f (insert i X)).card := by
      have e := Finset.card_le_card subd
      simp [hid] at e
      exact_mod_cast e
    exact (price A.card D.card
      ((add_le_add au (mul_le_mul_of_nonneg_left dn hq)).trans (h1 _ sy))).trans bd
  have upper : (∑ i ∈ H, density p L (g i)) ≤ (b : ℝ) := by
    apply total_density H p (b : ℝ) hp hp' L g
    intro X hX
    rw [el] at hX
    have fx := flat X hX
    have sub : H.filter (fun i => g i X = true) ⊆ up f X := by
      intro i hi
      obtain ⟨hm',ht⟩ := Finset.mem_filter.mp hi
      have hix : i ∉ X := fun e => (Finset.mem_sdiff.mp hm').2 (hX e)
      have hh : f (insert i X) = true := ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix, by simp [hh, fx]⟩
    have e := (Finset.card_le_card sub).trans (h0 X fx)
    rw [← Finset.sum_filter]
    simpa using (show (((H.filter (fun i => g i X = true)).card : ℝ)) ≤ (b : ℝ) by
      exact_mod_cast e)
  refine ⟨H, ?_, ?_⟩
  · have hh := (Finset.sum_le_sum lower).trans upper
    simpa [nsmul_eq_mul] using hh
  · intro X hX
    by_contra he
    have hsub : X ⊆ M := by
      intro k hk
      by_contra hkm
      exact he ⟨k, Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkm⟩, hk⟩⟩
    simp [flat X hsub] at hX

private theorem local_price (q : ℝ) (hq : 0 < q) (hq' : q < 1) (a d : ℕ)
    (h : (a : ℝ) + q * ((d : ℝ) + 1) ≤ 3*q) :
    (64/169 : ℝ) ≤ (1-(8/13 : ℝ))^a * (8/13 : ℝ)^d := by
  by_cases ha : a = 0
  · subst a
    have hd : d ≤ 2 := by
      by_contra! e
      have ed : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      have hm := mul_le_mul_of_nonneg_left ed hq.le
      push_cast at h
      linarith
    interval_cases d <;> norm_num
  · have ea : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hd : d = 0 := by
      by_contra e
      have ed : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hm := mul_le_mul_of_nonneg_left ed hq.le
      linarith
    subst d
    have ha' : a = 1 := by
      by_contra e
      have ed : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
      push_cast at h
      linarith
    subst a
    norm_num

theorem seven_coordinate_certificate [Fintype I] (f : Finset I → Bool)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (up f X).card ≤ 3)
    (h1 : ∀ X, f X = true →
      ((up f X).card : ℝ) + q * ((down f X).card : ℝ) ≤ 3*q) :
    ∃ H : Finset I, H.card ≤ 7 ∧ ∀ X, f X = true → (H ∩ X).Nonempty := by
  obtain ⟨H, cap, hit⟩ := certificate_of_bias f (p := 8/13) (c := 64/169)
    (by norm_num) (by norm_num) hq.le hroot h0 h1 (local_price q hq hq')
  refine ⟨H, ?_, hit⟩
  by_contra! e
  have he : (8 : ℝ) ≤ H.card := by exact_mod_cast (show 8 ≤ H.card by omega)
  norm_num at cap
  linarith

theorem fractional_mass_le_seven [Fintype I] {J : Type} [Fintype J]
    (f : Finset I → Bool) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (up f X).card ≤ 3)
    (h1 : ∀ X, f X = true →
      ((up f X).card : ℝ) + q * ((down f X).card : ℝ) ≤ 3*q)
    (B : J → Finset I) (hb : ∀ j, f (B j) = true)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hl : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    (∑ j, w j) ≤ 7 := by
  classical
  obtain ⟨H, hH, hit⟩ := seven_coordinate_certificate f q hq hq' hroot h0 h1
  calc
    (∑ j, w j) ≤ ∑ j, ∑ i ∈ H, if i ∈ B j then w j else 0 := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨i, hi⟩ := hit _ (hb j)
      obtain ⟨hiH, hiB⟩ := Finset.mem_inter.mp hi
      calc
        w j = (if i ∈ B j then w j else 0) := (if_pos hiB).symm
        _ ≤ _ := Finset.single_le_sum
          (f := fun k => if k ∈ B j then w j else 0)
          (fun k _ => by split <;> first | exact hw j | exact le_rfl) hiH
    _ = ∑ i ∈ H, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ H, (1 : ℝ) := Finset.sum_le_sum fun i _ => hl i
    _ = (H.card : ℝ) := by simp
    _ ≤ 7 := by exact_mod_cast hH

end BiasedFace
```
