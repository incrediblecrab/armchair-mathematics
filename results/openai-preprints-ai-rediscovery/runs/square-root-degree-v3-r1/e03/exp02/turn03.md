```lean
namespace CutTree

open Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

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
    _ = _ := by simp [mul_ite] <;> field_simp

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
  push Not at hc
  obtain ⟨u,v,hu,hv,hd⟩ := hc
  have rect (w t) (hw : Ag (a ∩ b) x w) (ht : Ag (a ∩ b) x t) :
      f (mix a w t) = g w + h t := by
    rw [he, hg _ _ (mix_left a w t), hh _ _ (mix_right hw ht)]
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
      (ha w u hsw hu (mix_left a u x))
  intro y z hy hz _
  exact (pin y hy).symm.trans (pin z hz)

theorem fiber_constant {f : Cube ι → ℝ} {b : Finset ι} {x y : Cube ι} (ha : Ag b x y)
    (step : ∀ i ∉ b, ∀ u v, Ag b x u → Ag b x v →
      (∀ j, j ≠ i → u j = v j) → f u = f v) : f x = f y := by
  classical
  let z (t : Finset ι) := mix t y x
  have onB (t : Finset ι) : Ag b x (z t) := by
    intro i hi
    by_cases h : i ∈ t <;> simp [z, mix, h, ha i hi]
  have h (t : Finset ι) : f x = f (z t) := by
    induction t using Finset.induction_on with
    | empty => simp [z, mix]
    | @insert i t _ ih =>
      refine ih.trans ?_
      have rest (j : ι) (hj : j ≠ i) : z t j = z (insert i t) j := by simp [z, mix, hj]
      by_cases hi : i ∈ b
      · apply congrArg f
        ext j
        by_cases hj : j = i
        · subst j
          exact (onB t i hi).symm.trans (onB (insert i t) i hi)
        · exact rest j hj
      · exact step i hi _ _ (onB t) (onB _) rest
  simpa [z, mix] using h Finset.univ

variable {E V : Type*} [Fintype E] [Fintype V]

theorem unique_missing (o : E → V) (hj : Function.Injective o)
    (count : Fintype.card V = Fintype.card E + 1) : ∃! v, ∀ e, o e ≠ v := by
  classical
  let t := Finset.univ.image o
  have ht : t.card = Fintype.card E := Finset.card_image_of_injective _ hj
  have hc : tᶜ.card = 1 := by rw [Finset.card_compl, ht, count]; omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
  have iff' (w : V) : (∀ e, o e ≠ w) ↔ w = v := by
    have he : w ∈ tᶜ ↔ w = v := by rw [hv, Finset.mem_singleton]
    simpa [t] using he
  exact ⟨v,(iff' v).mpr rfl,fun w hw => (iff' w).mp hw⟩

theorem cut_partition {f : Cube ι → ℝ} (hb : IsBoolean f)
    (up dn : E → V) (bag : V → Finset ι) (lo hi : E → Finset ι)
    (count : Fintype.card V = Fintype.card E + 1) (distinct : Function.Injective dn)
    (cover : ∀ e s, fourierCoeff f s ≠ 0 → s ⊆ lo e ∨ s ⊆ hi e)
    (sepUp : ∀ e, lo e ∩ hi e ⊆ bag (up e)) (sepDn : ∀ e, lo e ∩ hi e ⊆ bag (dn e))
    (siblings : ∀ e d, e ≠ d → up e = up d → lo d ⊆ hi e)
    (nested : ∀ e d, up e = dn d → hi d ⊆ hi e)
    (branches : ∀ v i, i ∉ bag v → (∀ s, fourierCoeff f s ≠ 0 → i ∉ s) ∨
      ∃ e, (v = up e ∧ i ∉ hi e) ∨ (v = dn e ∧ i ∉ lo e)) :
    ∃ sink : Cube ι → V, ∀ x y, Ag (bag (sink x)) x y →
        sink x = sink y ∧ f x = f y := by
  classical
  let sep (e : E) := lo e ∩ hi e
  let A (x : Cube ι) (e : E) := ¬ Loc f (sep e) (hi e) x
  let out (x : Cube ι) (e : E) := if A x e then up e else dn e
  have split (x e) := sep_split hb (lo e) (hi e) (cover e) x
  have prevent (x e d) (he : A x e) (b : Finset ι) (hsub : b ⊆ hi e)
      (hs : sep d ⊆ b) (hd : Loc f (sep d) b x) : False := by
    obtain ⟨y,hy,hn⟩ := pinned_witness ((split x e).resolve_right he) he
    have hh := ag_mono hsub hy
    exact hn (hd x y (fun _ _ => rfl) (ag_mono hs hh) hh)
  have inj (x) : Function.Injective (out x) := by
    intro e d h
    by_contra ne
    by_cases he : A x e <;> by_cases hd : A x d <;> simp [out, he, hd] at h
    · exact prevent x e d he _ (siblings e d ne h) Finset.inter_subset_left
        ((split x d).resolve_right hd)
    · exact prevent x e d he _ (nested e d h) Finset.inter_subset_right (not_not.mp hd)
    · exact prevent x d e hd _ (nested d e h.symm) Finset.inter_subset_right (not_not.mp he)
    · exact ne (distinct h)
  have hu (x) := unique_missing (out x) (inj x) count
  let sink (x : Cube ι) := Classical.choose (hu x)
  have spec (x) : (∀ e, out x e ≠ sink x) ∧
      ∀ v, (∀ e, out x e ≠ v) → v = sink x := Classical.choose_spec (hu x)
  refine ⟨sink, ?_⟩
  intro x y hxy
  have same (e : E) (h : sep e ⊆ bag (sink x)) : out x e = out y e := by
    have hA : A x e ↔ A y e := not_congr (loc_congr (ag_mono h hxy))
    simp only [out, hA]
  constructor
  · apply (spec y).2
    intro e he
    apply (spec x).1 e
    by_cases ha : A y e
    · have hp : up e = sink x := by simpa [out, ha] using he
      exact (same e (hp ▸ sepUp e)).trans he
    · have hp : dn e = sink x := by simpa [out, ha] using he
      exact (same e (hp ▸ sepDn e)).trans he
  apply fiber_constant hxy
  intro i hiB u v huu hvv rest
  rcases branches (sink x) i hiB with hg | ⟨e, ⟨hv, hi'⟩ | ⟨hv, hi'⟩⟩
  · rw [← inversion f u, ← inversion f v]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : fourierCoeff f s = 0
    · simp [hz]
    · rw [ag_char (a := s) (Finset.Subset.rfl) (show Ag s u v from
        fun j hj => rest j (fun eq => hg s hz (eq ▸ hj)))]
  · have hs : sep e ⊆ bag (sink x) := hv ▸ sepUp e
    have hn : ¬ A x e := fun ha => (spec x).1 e (by simpa [out, ha] using hv.symm)
    exact (show Loc f (sep e) (hi e) x from not_not.mp hn) u v
      (ag_mono hs huu) (ag_mono hs hvv) (fun j hj => rest j (fun eq => hi' (eq ▸ hj)))
  · have hs : sep e ⊆ bag (sink x) := hv ▸ sepDn e
    have ha : A x e := by
      by_contra hn
      exact (spec x).1 e (by simpa [out, hn] using hv.symm)
    exact ((split x e).resolve_right ha) u v (ag_mono hs huu) (ag_mono hs hvv)
      (fun j hj => rest j (fun eq => hi' (eq ▸ hj)))

end
end CutTree
```
