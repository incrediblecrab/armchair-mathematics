```lean
namespace JoinPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Ag (s : Finset ι) (x y : Cube ι) : Prop := ∀ i ∈ s, x i = y i

def Loc (f : Cube ι → ℝ) (s a : Finset ι) (x : Cube ι) : Prop :=
  ∀ y z, Ag s x y → Ag s x z → Ag a y z → f y = f z

def mix (a : Finset ι) (u v : Cube ι) : Cube ι := fun i => if i ∈ a then u i else v i

theorem ag_mono {s t : Finset ι} {x y : Cube ι} (h : s ⊆ t) (k : Ag t x y) :
    Ag s x y := fun i hi => k i (h hi)

theorem ag_char {a s : Finset ι} {y z : Cube ι} (hs : s ⊆ a)
    (h : Ag a y z) : character s y = character s z := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (hs hi)]

theorem loc_congr {f : Cube ι → ℝ} {a s : Finset ι} {x w : Cube ι} (h : Ag s x w) :
    Loc f s a x ↔ Loc f s a w := by
  constructor
  · intro l y z hy hz
    exact l y z (fun i hi => (h i hi).trans (hy i hi))
      (fun i hi => (h i hi).trans (hz i hi))
  · intro l y z hy hz
    exact l y z (fun i hi => (h i hi).symm.trans (hy i hi))
      (fun i hi => (h i hi).symm.trans (hz i hi))

theorem mix_left (a : Finset ι) (u v : Cube ι) : Ag a (mix a u v) u := by
  intro i hi
  simp [mix, hi]

theorem mix_right {a b : Finset ι} {x u v : Cube ι}
    (hu : Ag (a ∩ b) x u) (hv : Ag (a ∩ b) x v) : Ag b (mix a u v) v := by
  intro i hi
  by_cases ha : i ∈ a
  · simpa [mix, ha] using
      (hu i (Finset.mem_inter.mpr ⟨ha, hi⟩)).symm.trans (hv i (Finset.mem_inter.mpr ⟨ha, hi⟩))
  · simp [mix, ha]

theorem inversion (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  have ker (u v : Cube ι) :
      ∑ s : Finset ι, character s u * character s v =
        if u = v then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∏ i, (1 + sign (u i) * sign (v i)) := by
        rw [Finset.prod_one_add, Finset.powerset_univ]
        simp only [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with he
        · subst v
          have h (i : ι) : 1 + sign (u i) * sign (u i) = 2 := by
            cases u i <;> norm_num [sign]
          simp [h, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
            by_contra! hh
            exact he (funext hh)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hu : u i <;> cases hv : v i <;> simp_all [sign]
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ s : Finset ι, ∑ y : Cube ι,
        ((Fintype.card (Cube ι) : ℝ)⁻¹ * f y) * (character s y * character s x) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [fourierCoeff, average, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y : Cube ι, ((Fintype.card (Cube ι) : ℝ)⁻¹ * f y) *
        (if y = x then (Fintype.card (Cube ι) : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, ker]
    _ = _ := by simp [mul_ite, mul_right_comm, hc]

theorem sep_split {f : Cube ι → ℝ} (hb : IsBoolean f)
    (a b : Finset ι) (cover : ∀ s, fourierCoeff f s ≠ 0 → s ⊆ a ∨ s ⊆ b)
    (x : Cube ι) : Loc f (a ∩ b) a x ∨ Loc f (a ∩ b) b x := by
  classical
  let g (y : Cube ι) := ∑ s : Finset ι, if s ⊆ a then fourierCoeff f s * character s y else 0
  let h (y : Cube ι) := ∑ s : Finset ι, if s ⊆ a then 0 else fourierCoeff f s * character s y
  have he (y) : f y = g y + h y := by
    rw [← inversion f y]
    dsimp only [g, h]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  have hg (y z) (hh : Ag a y z) : g y = g z := by
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · rw [ag_char hs hh]
    · rfl
  have hh (y z) (hk : Ag b y z) : h y = h z := by
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · rfl
    · by_cases hz : fourierCoeff f s = 0
      · simp [hz]
      · rw [ag_char ((cover s hz).resolve_left hs) hk]
  by_cases hc : ∀ y z, Ag (a ∩ b) x y → Ag (a ∩ b) x z → g y = g z
  · right
    intro y z hy hz hyz
    rw [he y, he z, hc y z hy hz, hh y z hyz]
  left
  push_neg at hc
  obtain ⟨u,v,hu,hv,hd⟩ := hc
  have rect (w t) (hw : Ag (a ∩ b) x w) (ht : Ag (a ∩ b) x t) :
      f (mix a w t) = g w + h t := by
    rw [he, hg _ _ (mix_left ..), hh _ _ (mix_right hw ht)]
  have corners (w t) (hw : Ag (a ∩ b) x w) (ht : Ag (a ∩ b) x t) :
      g w + h t = -1 ∨ g w + h t = 1 := rect w t hw ht ▸ hb (mix a w t)
  intro y z hy hz hayz
  have hx : h y = h z := by
    rcases corners u y hu hy with h₁ | h₁ <;> rcases corners v y hv hy with h₂ | h₂ <;>
      rcases corners u z hu hz with h₃ | h₃ <;> rcases corners v z hv hz with h₄ | h₄ <;>
      first | exfalso; apply hd; linarith | linarith
  rw [he y, he z, hg y z hayz, hx]

theorem pinned_witness {f : Cube ι → ℝ} {a b : Finset ι} {x : Cube ι}
    (ha : Loc f (a ∩ b) a x) (hb : ¬ Loc f (a ∩ b) b x) :
    ∃ y, Ag b x y ∧ f x ≠ f y := by
  classical
  by_contra! h
  apply hb
  have pin (u : Cube ι) (hu : Ag (a ∩ b) x u) : f x = f u := by
    let w := mix a u x
    have hw : Ag b w x := mix_right hu (fun _ _ => rfl)
    have hsw : Ag (a ∩ b) x w := fun i hi => (hw i (Finset.mem_inter.mp hi).2).symm
    exact (h w (fun i hi => (hw i hi).symm)).trans
      (ha w u hsw hu (mix_left ..))
  intro y z hy hz _
  exact (pin y hy).symm.trans (pin z hz)

theorem three_bag_partition {f : Cube ι → ℝ} (hb : IsBoolean f)
    (a m c : Finset ι) (join : a ∩ c ⊆ m)
    (cover : ∀ s, fourierCoeff f s ≠ 0 → s ⊆ a ∨ s ⊆ m ∨ s ⊆ c) :
    ∃ bag : Cube ι → Finset ι, (∀ x, bag x = a ∨ bag x = m ∨ bag x = c) ∧
      ∀ x y, Ag (bag x) x y → bag x = bag y ∧ f x = f y := by
  classical
  let sl := a ∩ (m ∪ c)
  let sr := c ∩ (m ∪ a)
  have hlm : sl ⊆ m := by
    intro i hi
    obtain ⟨ha, hm | hc⟩ := Finset.mem_inter.mp hi |>.imp_right Finset.mem_union.mp
    · exact hm
    · exact join (Finset.mem_inter.mpr ⟨ha,hc⟩)
  have hrm : sr ⊆ m := by
    intro i hi
    obtain ⟨hc, hm | ha⟩ := Finset.mem_inter.mp hi |>.imp_right Finset.mem_union.mp
    · exact hm
    · exact join (Finset.mem_inter.mpr ⟨ha,hc⟩)
  let L (x : Cube ι) := ¬ Loc f sl (m ∪ c) x
  let R (x : Cube ι) := ¬ Loc f sr (m ∪ a) x
  have splitL (x) := sep_split hb a (m ∪ c) (by
    intro s hs
    rcases cover s hs with h | h | h
    · exact Or.inl h
    · exact Or.inr (h.trans Finset.subset_union_left)
    · exact Or.inr (h.trans Finset.subset_union_right)) x
  have splitR (x) := sep_split hb c (m ∪ a) (by
    intro s hs
    rcases cover s hs with h | h | h
    · exact Or.inr (h.trans Finset.subset_union_right)
    · exact Or.inr (h.trans Finset.subset_union_left)
    · exact Or.inl h) x
  have exc (x) (hl : L x) (hr : R x) : False := by
    obtain ⟨y,hy,hd⟩ := pinned_witness (splitL x |>.resolve_right hl) hl
    have hc : Ag c x y := ag_mono Finset.subset_union_right hy
    exact hd ((splitR x |>.resolve_right hr) x y (fun _ _ => rfl)
      (ag_mono Finset.inter_subset_left hc) hc)
  let bag (x : Cube ι) := if L x then a else if R x then c else m
  refine ⟨bag, ?_, ?_⟩
  · intro x
    dsimp only [bag]
    split_ifs <;> simp
  intro x y hxy
  by_cases hl : L x
  · have ha : Ag a x y := by simpa [bag, hl] using hxy
    have hs : Ag sl x y := ag_mono Finset.inter_subset_left ha
    have hly : L y := fun h => hl ((loc_congr hs).mpr h)
    exact ⟨by simp [bag, hl, hly],
      (splitL x |>.resolve_right hl) x y (fun _ _ => rfl) hs ha⟩
  by_cases hr : R x
  · have hc : Ag c x y := by simpa [bag, hl, hr] using hxy
    have hs : Ag sr x y := ag_mono Finset.inter_subset_left hc
    have hry : R y := fun h => hr ((loc_congr hs).mpr h)
    have hly : ¬ L y := fun h => exc y h hry
    exact ⟨by simp [bag, hl, hr, hly, hry],
      (splitR x |>.resolve_right hr) x y (fun _ _ => rfl) hs hc⟩
  have hm : Ag m x y := by simpa [bag, hl, hr] using hxy
  have hsl := ag_mono hlm hm
  have hsr := ag_mono hrm hm
  have hly : ¬ L y := fun h => hl (fun l => h ((loc_congr hsl).mp l))
  have hry : ¬ R y := fun h => hr (fun l => h ((loc_congr hsr).mp l))
  refine ⟨by simp [bag, hl, hr, hly, hry], ?_⟩
  have l : Loc f sl (m ∪ c) x := not_not.mp hl
  have r : Loc f sr (m ∪ a) x := not_not.mp hr
  let w := mix (m ∪ c) x y
  have h₁ : Ag (m ∪ c) w x := mix_left ..
  have h₂ : Ag (m ∪ a) w y := by
    apply mix_right (x := x) (fun _ _ => rfl)
    apply ag_mono _ hm
    intro i hi
    obtain ⟨hmc,hma⟩ := Finset.mem_inter.mp hi
    rcases Finset.mem_union.mp hmc with h | hc
    · exact h
    rcases Finset.mem_union.mp hma with h | ha
    · exact h
    exact join (Finset.mem_inter.mpr ⟨ha,hc⟩)
  have hwm : Ag m x w := fun i hi => (h₁ i (Finset.mem_union_left _ hi)).symm
  exact (l w x (ag_mono hlm hwm) (fun _ _ => rfl) h₁).symm.trans
    (r w y (ag_mono hrm hwm) hsr h₂)

end JoinPath
```
