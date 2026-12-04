```lean
namespace FractionalFace

open scoped Classical BigOperators

noncomputable def diff {I : Type} (T : Finset I) (z v : I → Bool) : Finset I :=
  T.filter fun i => v i ≠ z i

noncomputable def pin {I : Type} (T : Finset I) (z e : I → Bool) : I → Bool :=
  fun i => if i ∈ T then z i else e i

noncomputable def load {I J : Type} [Fintype J] (w : J → ℝ)
    (y : I → Bool) (E : J → I → Bool) (i : I) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => E j i ≠ y i), w j

noncomputable def failed {I J : Type} [Fintype J] (f : (I → Bool) → Bool)
    (T : Finset I) (z : I → Bool) (E : J → I → Bool) : Finset J :=
  Finset.univ.filter fun j => f (pin T z (E j)) = f z

private theorem bit_not {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem repair {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (T : Finset I) (z e : I → Bool) (he : f e ≠ f z) :
    ∃ v : I → Bool, f v ≠ f z ∧
      (∀ i, i ∉ diff T z e → v i = e i) ∧
      (f (pin T z e) ≠ f z → diff T z v = ∅) ∧
      diff T z v ⊆ (diff T z e).filter (fun i => f (flip v {i}) ≠ f v) := by
  classical
  let U := Finset.univ.filter fun v : I → Bool =>
    f v ≠ f z ∧ ∀ i, i ∉ diff T z e → v i = e i
  have memU (v : I → Bool) :
      v ∈ U ↔ f v ≠ f z ∧ ∀ i, i ∉ diff T z e → v i = e i := by simp [U]
  obtain ⟨v, hv, hm⟩ := U.exists_min_image (fun u => (diff T z u).card)
    ⟨e, (memU e).mpr ⟨he, fun _ _ => rfl⟩⟩
  obtain ⟨hvf, hvo⟩ := (memU v).mp hv
  refine ⟨v, hvf, hvo, ?_, ?_⟩
  · intro hp
    have hpout (i : I) (hi : i ∉ diff T z e) : pin T z e i = e i := by
      by_cases ht : i ∈ T
      · have hb : e i = z i := by
          by_contra h
          exact hi (Finset.mem_filter.mpr ⟨ht, h⟩)
        simp [pin, ht, hb]
      · simp [pin, ht]
    have hnil : diff T z (pin T z e) = ∅ := by
      ext i
      by_cases hi : i ∈ T <;> simp [diff, pin, hi]
    have h := hm (pin T z e) ((memU _).mpr ⟨hp, hpout⟩)
    change (diff T z v).card ≤ (diff T z (pin T z e)).card at h
    rw [hnil, Finset.card_empty] at h
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  · intro i hi
    obtain ⟨hit, hib⟩ := Finset.mem_filter.mp hi
    have hie : i ∈ diff T z e := by
      by_contra hn
      have hh : e i ≠ z i := by simpa only [hvo i hn] using hib
      exact hn (Finset.mem_filter.mpr ⟨hit, hh⟩)
    refine Finset.mem_filter.mpr ⟨hie, ?_⟩
    intro hsame
    have hout (k : I) (hk : k ∉ diff T z e) : flip v {i} k = e k := by
      have hki : k ≠ i := by
        intro h
        subst k
        exact hk hie
      simpa [flip, hki] using hvo k hk
    have hu := (memU (flip v {i})).mpr ⟨by simpa only [hsame] using hvf, hout⟩
    have hd : diff T z (flip v {i}) = (diff T z v).erase i := by
      ext k
      by_cases hki : k = i
      · subst k
        simp [diff, flip, bit_not hib]
      · simp [diff, flip, hki]
    have hh := hm (flip v {i}) hu
    change (diff T z v).card ≤ (diff T z (flip v {i})).card at hh
    rw [hd, Finset.card_erase_of_mem hi] at hh
    have hpos := Finset.card_pos.mpr ⟨i, hi⟩
    omega

private theorem sum_load {I J : Type} [Fintype J] (w : J → ℝ)
    (T : Finset I) (z : I → Bool) (E : J → I → Bool) :
    (∑ i ∈ T, load w z E i) = ∑ j, w j * ((diff T z (E j)).card : ℝ) := by
  classical
  simp only [load, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i ∈ T, if E j i ≠ z i then w j else 0) =
        ∑ _i ∈ diff T z (E j), w j := by rw [diff, Finset.sum_filter]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- At one compressed fractional packing, every face admits the following cut.
Only rows that fail after pinning the face need repair. At coordinate `i` even
a failed row costs no capacity if its old endpoint already agrees with `z`.
The repair cost of each remaining row is bounded by the opposite sensitivity
on its own subcube, not necessarily the global sensitivity. -/
theorem fractional_face_cut {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (initial : J → I → Bool)
    (w : J → ℝ) (cap : I → ℝ) (hw : ∀ j, 0 ≤ w j)
    (he : ∀ j, f (initial j) ≠ f x)
    (hc : ∀ i, load w x initial i ≤ cap i) :
    ∃ (y : I → Bool) (E : J → I → Bool),
      f y = f x ∧ (∀ j, f (E j) ≠ f y) ∧ (∀ i, load w y E i ≤ cap i) ∧
      ∀ (T : Finset I) (z : I → Bool), f z = f y →
        (∀ i, i ∉ T → z i = y i) →
        (∀ i ∈ T,
          (∑ j ∈ (failed f T z E).filter (fun j => E j i ≠ z i), w j) ≤ cap i) →
        ∀ k : J → ℕ,
          (∀ j ∈ failed f T z E, ∀ v : I → Bool, f v ≠ f z →
            (∀ i, i ∉ diff T z (E j) → v i = E j i) →
            ((diff T z (E j)).filter (fun i => f (flip v {i}) ≠ f v)).card ≤ k j) →
          (∑ i ∈ T, load w y E i) ≤ ∑ j ∈ failed f T z E, w j * (k j : ℝ) := by
  classical
  let states := Finset.univ.filter fun p : (I → Bool) × (J → I → Bool) =>
    f p.1 = f x ∧ (∀ j, f (p.2 j) ≠ f p.1) ∧ ∀ i, load w p.1 p.2 i ≤ cap i
  have memSt (p : (I → Bool) × (J → I → Bool)) :
      p ∈ states ↔
        f p.1 = f x ∧ (∀ j, f (p.2 j) ≠ f p.1) ∧ ∀ i, load w p.1 p.2 i ≤ cap i := by
    simp [states]
  obtain ⟨⟨y, E⟩, hs, hmin⟩ := states.exists_min_image
    (fun p => ∑ i, load w p.1 p.2 i) ⟨(x, initial), (memSt _).mpr ⟨rfl, he, hc⟩⟩
  obtain ⟨hy, hE, hcap⟩ := (memSt _).mp hs
  refine ⟨y, E, hy, hE, hcap, ?_⟩
  intro T z hz hzout hfit k hk
  let B := failed f T z E
  have hgood (j : J) (hj : j ∉ B) : f (pin T z (E j)) ≠ f z := by
    simpa [B, failed] using hj
  choose V hV hVo hzero hsen using
    fun j => repair f T z (E j) (by simpa only [hz] using hE j)
  have hout (i : I) (hi : i ∉ T) : load w z V i = load w y E i := by
    have ho (j : J) : V j i = E j i :=
      hVo j i (fun h => hi (Finset.mem_filter.mp h).1)
    simp only [load, ho, hzout i hi]
  have hcapV (i : I) : load w z V i ≤ cap i := by
    by_cases hi : i ∈ T
    · apply le_trans _ (hfit i hi)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw j)
      intro j hj
      have hd : i ∈ diff T z (V j) :=
        Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hj).2⟩
      have hB : j ∈ B := by
        by_contra hn
        simpa [hzero j (hgood j hn)] using hd
      exact Finset.mem_filter.mpr
        ⟨hB, (Finset.mem_filter.mp (Finset.mem_filter.mp (hsen j hd)).1).2⟩
    · exact (hout i hi).le.trans (hcap i)
  have hopt : (∑ i, load w y E i) ≤ ∑ i, load w z V i :=
    hmin (z,V) ((memSt _).mpr ⟨hz.trans hy, hV, hcapV⟩)
  have hrest : (∑ i ∈ Tᶜ, load w z V i) = ∑ i ∈ Tᶜ, load w y E i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hout i (Finset.mem_compl.mp hi)
  calc
    (∑ i ∈ T, load w y E i) ≤ ∑ i ∈ T, load w z V i := by
      linarith only [Finset.sum_add_sum_compl T (load w y E),
        Finset.sum_add_sum_compl T (load w z V), hrest, hopt]
    _ = ∑ j, w j * ((diff T z (V j)).card : ℝ) := sum_load w T z V
    _ = ∑ j ∈ B, w j * ((diff T z (V j)).card : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [hzero j (hgood j hj)]
    _ ≤ ∑ j ∈ failed f T z E, w j * (k j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j)
      exact_mod_cast (Finset.card_le_card (hsen j)).trans (hk j hj (V j) (hV j) (hVo j))

end FractionalFace
```
