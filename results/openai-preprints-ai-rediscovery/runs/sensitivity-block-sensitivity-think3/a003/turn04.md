```lean
open scoped Classical BigOperators

namespace ThinExits

private noncomputable def ups {I : Type} [Fintype I]
    (g : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ g (insert i X) ≠ g X

private noncomputable def downs {I : Type} [Fintype I]
    (g : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∈ X ∧ g (X.erase i) ≠ g X

/-- If a rejecting set has at most one accepting immediate subset, the
accepting supersets of `A` include the entire interval obtained by avoiding
the sensitive additions at `A`. -/
private theorem cone {I : Type} [Fintype I] (g : Finset I → Bool)
    (hd : ∀ T, g T = false → (downs g T).card ≤ 1)
    (A X : Finset I) (ha : g A = true) (hAX : A ⊆ X)
    (havoid : ∀ i ∈ ups g A, i ∉ X) : g X = true := by
  classical
  by_contra hn
  have hx : g X = false := by cases e : g X <;> simp_all
  let F := X.powerset.filter fun T => A ⊆ T ∧ g T = false
  have hxF : X ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (by rfl), hAX, hx⟩
  obtain ⟨T, ht, hmin⟩ := F.exists_min_image Finset.card ⟨X, hxF⟩
  have htX : T ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  obtain ⟨hat, htf⟩ := (Finset.mem_filter.mp ht).2
  have edge (i : I) (hi : i ∈ T) (hia : i ∉ A) : i ∈ downs g T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ?_⟩
    rw [htf]
    intro he
    have hsub : A ⊆ T.erase i := by
      intro a hab
      exact Finset.mem_erase.mpr ⟨fun e => hia (e ▸ hab), hat hab⟩
    have hm : T.erase i ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans htX), hsub, he⟩
    have hge := hmin _ hm
    have hcard := Finset.card_erase_of_mem hi
    have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨i, hi⟩)
    omega
  have hex : ∃ i ∈ T, i ∉ A := by
    by_contra! h
    have he : T = A := Finset.ext fun i => ⟨fun hi => h i hi, fun hi => hat hi⟩
    simp [he, ha] at htf
  obtain ⟨i, hi, hia⟩ := hex
  have he : insert i A = T := by
    ext j
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | h)
      · exact hi
      · exact hat h
    · intro hj
      by_cases h : j ∈ A
      · exact Or.inr h
      · exact Or.inl (Finset.card_le_one.mp (hd T htf) j (edge j hj h) i (edge i hi hia))
  exact havoid i (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hia, by simp [he, htf, ha]⟩) (htX hi)

private theorem maximal_zero {I : Type} [Fintype I] (g : Finset I → Bool)
    (hzero : g ∅ = false) (k : ℕ) (hu : ∀ X, g X = false → (ups g X).card ≤ k)
    (Y : Finset I) : ∃ X ⊆ Y, g X = false ∧ (Y \ X).card ≤ k := by
  classical
  let F := Y.powerset.filter fun X => g X = false
  have hm : ∅ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hzero⟩
  obtain ⟨X, hx, hmax⟩ := F.exists_max_image Finset.card ⟨∅, hm⟩
  have hXY := Finset.mem_powerset.mp (Finset.mem_filter.mp hx).1
  have hxf := (Finset.mem_filter.mp hx).2
  refine ⟨X, hXY, hxf, (Finset.card_le_card ?_).trans (hu X hxf)⟩
  intro i hi
  obtain ⟨hiy, hix⟩ := Finset.mem_sdiff.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix, ?_⟩
  rw [hxf]
  intro he
  have hm' : insert i X ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiy hXY), he⟩
  have hh := hmax _ hm'
  have hc : (insert i X).card = X.card + 1 := by simp [hix]
  omega

private theorem certificate {I : Type} [Fintype I] (g : Finset I → Bool)
    (hzero : g ∅ = false) (k : ℕ)
    (hu : ∀ X, g X = false → (ups g X).card ≤ k)
    (hd : ∀ X, g X = false → (downs g X).card ≤ 1)
    (hp : ∀ A, g A = true → 2 ≤ (downs g A).card → (ups g A).card ≤ 1) :
    ∃ C : Finset I, C.card ≤ 3 * k ∧ ∀ Z, Disjoint Z C → g Z = false := by
  classical
  obtain ⟨X, _, hx, hK⟩ := maximal_zero g hzero k hu Finset.univ
  let D := downs g X
  let Y := Finset.univ \ D
  obtain ⟨M, hMY, hm, hM⟩ := maximal_zero g hzero k hu Y
  let U := ups g ∅
  let K := Finset.univ \ X
  let C := (U ∪ K) ∪ (Y \ M)
  have hcU : U.card ≤ k := hu _ hzero
  have hcK : K.card ≤ k := hK
  refine ⟨C, ?_, ?_⟩
  · have h₁ := Finset.card_union_le U K
    have h₂ := Finset.card_union_le (U ∪ K) (Y \ M)
    change ((U ∪ K) ∪ (Y \ M)).card ≤ 3 * k
    omega
  intro Z hdis
  by_contra hn
  have hz : g Z = true := by cases e : g Z <;> simp_all
  let F := Z.powerset.filter fun A => g A = true
  have hzF : Z ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (by rfl), hz⟩
  obtain ⟨A, ham, hmin⟩ := F.exists_min_image Finset.card ⟨Z, hzF⟩
  have hAZ := Finset.mem_powerset.mp (Finset.mem_filter.mp ham).1
  have ha := (Finset.mem_filter.mp ham).2
  have hnot (i : I) (hi : i ∈ A) : i ∉ C :=
    fun hic => Finset.disjoint_left.mp hdis (hAZ hi) hic
  have hAX : A ⊆ X := by
    intro i hi
    by_contra hix
    have hik : i ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hix⟩
    exact hnot i hi (Finset.mem_union_left _ (Finset.mem_union_right _ hik))
  have htwo : 2 ≤ A.card := by
    have hne : A ≠ ∅ := by
      intro e
      simp [e, hzero] at ha
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    by_contra! h
    have hc : A.card = 1 := by omega
    obtain ⟨i, he⟩ := Finset.card_eq_one.mp hc
    have hsingle : g {i} = true := he ▸ ha
    have hiU : i ∈ U := by simp [U, ups, hzero, hsingle]
    exact hnot i (by simp [he]) (Finset.mem_union_left _ (Finset.mem_union_left _ hiU))
  have hAd : A ⊆ downs g A := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ?_⟩
    rw [ha]
    intro he
    have hm' : A.erase i ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hAZ), he⟩
    have hh := hmin _ hm'
    have hc := Finset.card_erase_of_mem hi
    omega
  have hsmall := hp A ha (htwo.trans (Finset.card_le_card hAd))
  have hex : ∃ j ∈ ups g A, j ∈ X := by
    by_contra! h
    have hh := cone g hd A X ha hAX h
    simp [hx] at hh
  obtain ⟨j, hj, hjX⟩ := hex
  have hjA : j ∉ A := (Finset.mem_filter.mp hj).2.1
  have uniq (i : I) (hi : i ∈ ups g A) : i = j :=
    Finset.card_le_one.mp hsmall i hi j hj
  have hxj : g (X.erase j) = true := by
    apply cone g hd A _ ha
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun e => hjA (e ▸ hi), hAX hi⟩
    · intro i hi
      rw [uniq i hi]
      simp
  have hjD : j ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hjX, by simp [hxj, hx]⟩
  have hAY : A ⊆ Y := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hid
    have e : i = j := Finset.card_le_one.mp (hd X hx) i hid j hjD
    exact hjA (e ▸ hi)
  have hAM : A ⊆ M := by
    intro i hi
    by_contra hnM
    exact hnot i hi (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hAY hi, hnM⟩))
  have hh : g M = true := by
    apply cone g hd A M ha hAM
    intro i hi him
    rw [uniq i hi] at him
    exact (Finset.mem_sdiff.mp (hMY him)).2 hjD
  simp [hm] at hh

/-- At weighted budget three, bit-cost ratios strictly between `3/2` and `2`
cannot yield a fractional counterexample: a single set of at most nine
coordinates meets every accepting block at zero. -/
theorem weighted_three_zero_certificate {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hzero : f (fun _ => false) = false)
    (q : ℝ) (hqlo : 3 < 2 * q) (hqhi : q < 2)
    (hb : ∀ x, (∑ i, if f (flip x {i}) ≠ f x then
                        (if x i then q else 1) else 0) ≤
                  (if f x then 3 * q else 3)) :
    ∃ C : Finset I, C.card ≤ 9 ∧ ∀ B, Disjoint B C →
      f (flip (fun _ => false) B) = false := by
  classical
  let m (X : Finset I) := flip (fun _ : I => false) X
  let g (X : Finset I) := f (m X)
  have hz : g ∅ = false := by simpa [g, m, flip] using hzero
  have budget (X : Finset I) :
      ((ups g X).card : ℝ) + q * ((downs g X).card : ℝ) ≤
        (if g X then 3 * q else 3) := by
    have toggle (i : I) : flip (m X) {i} =
        m (if i ∈ X then X.erase i else insert i X) := by
      funext a
      by_cases e : a = i
      · subst a
        by_cases hi : i ∈ X <;> simp [m, flip, hi]
      · by_cases hi : i ∈ X <;> simp [m, flip, hi, e]
    calc
      _ = (∑ _i ∈ ups g X, (1 : ℝ)) + ∑ _i ∈ downs g X, q := by
        simp [nsmul_eq_mul, mul_comm]
      _ = ∑ i, if f (flip (m X) {i}) ≠ f (m X) then
                (if m X i then q else 1) else 0 := by
        simp only [ups, downs, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [toggle i]
        change _ = if g (if i ∈ X then X.erase i else insert i X) ≠ g X
          then (if m X i then q else 1) else 0
        by_cases hi : i ∈ X
        · have hbit : m X i = true := by simp [m, flip, hi]
          simp [hi, hbit]
        · have hbit : m X i = false := by simp [m, flip, hi]
          simp [hi, hbit]
      _ ≤ _ := hb (m X)
  have hq : 0 ≤ q := by linarith
  apply certificate g hz 3
  · intro X hx
    have hh := budget X
    simp only [hx, Bool.false_eq_true, if_false] at hh
    have nn : 0 ≤ q * ((downs g X).card : ℝ) := mul_nonneg hq (by positivity)
    exact_mod_cast (show ((ups g X).card : ℝ) ≤ 3 by linarith)
  · intro X hx
    have hh := budget X
    simp only [hx, Bool.false_eq_true, if_false] at hh
    by_contra! hn
    have he : (2 : ℝ) ≤ ((downs g X).card : ℝ) := by
      exact_mod_cast (show 2 ≤ (downs g X).card from hn)
    have nn : (0 : ℝ) ≤ ((ups g X).card : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left he hq]
  · intro A ha hd
    have hh := budget A
    simp [ha] at hh
    have he : (2 : ℝ) ≤ ((downs g A).card : ℝ) := by exact_mod_cast hd
    by_contra! hn
    have hu : (2 : ℝ) ≤ ((ups g A).card : ℝ) := by
      exact_mod_cast (show 2 ≤ (ups g A).card from hn)
    linarith [mul_le_mul_of_nonneg_left he hq]

end ThinExits
```
