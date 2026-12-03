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
    | empty =>
      have hz : z ∅ = x := by funext j; simp [z, mix]
      rw [hz]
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
  have hz : z Finset.univ = y := by funext j; simp [z, mix]
  simpa only [hz] using h Finset.univ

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
    have ha : A x e := Classical.byContradiction (fun hn =>
      (spec x).1 e ((show out x e = dn e from if_neg hn).trans hv.symm))
    exact ((split x e).resolve_right ha) u v (ag_mono hs huu) (ag_mono hs hvv)
      (fun j hj => rest j (fun eq => hi' (eq ▸ hj)))

end
end CutTree

namespace SinkCylinder

open Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def toggle (i : ι) (x : Cube ι) : Cube ι := fun j => if j = i then !(x j) else x j

theorem twice (i : ι) (x : Cube ι) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem toggle_sign (i : ι) (x : Cube ι) : sign (toggle i x i) = -sign (x i) := by
  cases h : x i <;> norm_num [toggle, sign, h]

theorem fixed_agree {b : Finset ι} {i : ι} (hi : i ∉ b) (x : Cube ι) :
    ∀ j ∈ b, x j = toggle i x j := by
  intro j hj
  have h : j ≠ i := fun e => hi (e ▸ hj)
  simp [toggle, h]

theorem cancel_toggle (i : ι) (g : Cube ι → ℝ)
    (h : ∀ x, g (toggle i x) = -g x) : ∑ x, g x = 0 := by
  let e : Cube ι ≃ Cube ι := ⟨toggle i, toggle i, twice i, twice i⟩
  have hh := e.sum_comp g
  change ∑ x, g (toggle i x) = ∑ x, g x at hh
  simp only [h, Finset.sum_neg_distrib] at hh
  linarith

def Y (B : Cube ι → Finset ι) (i : ι) (x : Cube ι) : ℝ :=
  if i ∈ B x then sign (x i) else 0

def Stable (B : Cube ι → Finset ι) : Prop :=
  ∀ x y, (∀ j ∈ B x, x j = y j) → B x = B y

theorem replace_free (B : Cube ι → Finset ι) (hB : Stable B) (i : ι) (H : Cube ι → ℝ)
    (hh : ∀ x, i ∉ B x → H (toggle i x) = H x) :
    ∑ x, H x * Y B i x = ∑ x, H x * sign (x i) := by
  have unfix (x : Cube ι) (hx : i ∉ B x) : B (toggle i x) = B x :=
    (hB x _ (fixed_agree hx x)).symm
  have hz := cancel_toggle i (fun x => H x * Y B i x - H x * sign (x i)) (by
    intro x
    by_cases hx : i ∈ B x
    · have hy : i ∈ B (toggle i x) := by
        by_contra hn
        have he := unfix (toggle i x) hn
        rw [twice] at he
        exact hn (he ▸ hx)
      simp [Y, hx, hy]
    · simp [Y, unfix x hx, hx, hh x hx, toggle_sign])
  simpa only [Finset.sum_sub_distrib, sub_eq_zero] using hz

theorem cross_zero (B : Cube ι → Finset ι) (hB : Stable B) {i j : ι} (hij : i ≠ j) :
    ∑ x, Y B i x * Y B j x = 0 := by
  calc
    _ = ∑ x, Y B i x * sign (x j) := replace_free B hB j (Y B i) (by
      intro x hx
      have he := hB x _ (fixed_agree hx x)
      unfold Y
      rw [← he]
      simp only [toggle, if_neg hij])
    _ = ∑ x : Cube ι, sign (x j) * Y B i x := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : Cube ι, sign (x j) * sign (x i) :=
      replace_free B hB i (fun x => sign (x j)) (by
        intro x _
        simp [toggle, hij.symm])
    _ = 0 := cancel_toggle i _ (by
      intro x
      change sign (toggle i x j) * sign (toggle i x i) = -(sign (x j) * sign (x i))
      rw [toggle_sign]
      simp [toggle, hij.symm])

theorem score_second_moment (B : Cube ι → Finset ι) (hB : Stable B) (r : ι → ℝ) :
    (∑ x : Cube ι, (∑ i, r i * Y B i x) ^ 2) =
      ∑ x : Cube ι, ∑ i ∈ B x, r i ^ 2 := by
  have diag (i : ι) (x : Cube ι) : Y B i x * Y B i x = if i ∈ B x then 1 else 0 := by
    by_cases h : i ∈ B x <;> cases hv : x i <;> norm_num [Y, h, sign, hv]
  have moment (x : Cube ι) : (∑ i, r i * Y B i x) ^ 2 =
      ∑ i, ∑ j, (r i * r j) * (Y B i x * Y B j x) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∑ i, ∑ j, (r i * r j) * (∑ x, Y B i x * Y B j x) := by
      simp only [moment]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ i, (r i * r i) * (∑ x : Cube ι, if i ∈ B x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [diag]
      · intro j _ hji
        rw [cross_zero B hB hji.symm, mul_zero]
      · simp
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ i ∈ B x, (r i * r i) * (if i ∈ B x then (1 : ℝ) else 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ (B x))
          intro i _ hn
          simp [hn]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [hi, pow_two]

theorem weighted_bound {f : Cube ι → ℝ} (hb : IsBoolean f) (B : Cube ι → Finset ι)
    (closed : ∀ x y, (∀ j ∈ B x, x j = y j) → B x = B y ∧ f x = f y)
    (r : ι → ℝ) (D : ℝ) (cost : ∀ x, (∑ i ∈ B x, r i ^ 2) ≤ D) :
    (∑ i, fourierCoeff f {i} * r i) ^ 2 ≤ D := by
  classical
  let N : ℝ := Fintype.card (Cube ι)
  have hN : 0 < N := by dsimp [N]; positivity
  let R (x : Cube ι) := ∑ i, r i * Y B i x
  let z := ∑ i, fourierCoeff f {i} * r i
  have hB : Stable B := fun x y h => (closed x y h).1
  have co (i : ι) : N * fourierCoeff f {i} = ∑ x, f x * sign (x i) := by
    change N * (N⁻¹ * ∑ x, f x * character {i} x) = _
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    simp [character]
  have h1 : ∑ x, f x * R x = N * z := by
    calc
      _ = ∑ x, ∑ i, r i * (f x * Y B i x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [R]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, r i * (∑ x, f x * Y B i x) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ i, N * (fourierCoeff f {i} * r i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [replace_free B hB i f (fun x hx => (closed x _ (fixed_agree hx x)).2.symm), ← co i]
        ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h2 : ∑ x, R x ^ 2 ≤ N * D := calc
    _ = ∑ x : Cube ι, ∑ i ∈ B x, r i ^ 2 := score_second_moment B hB r
    _ ≤ ∑ _x : Cube ι, D := Finset.sum_le_sum fun x _ => cost x
    _ = _ := by simp [N, nsmul_eq_mul]
  have he (x : Cube ι) : (R x - z * f x)^2 = (R x ^ 2 - (2*z) * (f x * R x)) + z^2 := by
    rcases hb x with h | h <;> rw [h] <;> ring
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun (x : Cube ι) _ => sq_nonneg (R x - z * f x))
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  change 0 ≤ (∑ x, R x ^ 2) - (2*z) * (N*z) + N*z^2 at hs
  change z ^ 2 ≤ D
  apply le_of_not_gt
  intro hn
  nlinarith only [hs, h2, mul_pos hN (sub_pos.mpr hn)]

end
end SinkCylinder

namespace CutTree

open Classical
noncomputable section

variable {ι E V : Type*} [Fintype ι] [Fintype E] [Fintype V]

theorem tree_weighted {f : Cube ι → ℝ} (hb : IsBoolean f)
    (up dn : E → V) (bag : V → Finset ι) (below : E → V → Prop)
    (count : Fintype.card V = Fintype.card E + 1) (distinct : Function.Injective dn)
    (siblings : ∀ e d, e ≠ d → up e = up d → ∀ w, below d w → ¬ below e w)
    (nested : ∀ e d, up e = dn d → ∀ w, below e w → below d w)
    (firstEdge : ∀ v w, v ≠ w → ∃ e,
      (v = up e ∧ below e w) ∨ (v = dn e ∧ ¬ below e w))
    (running : ∀ e u v i, below e u → ¬ below e v → i ∈ bag u → i ∈ bag v →
      i ∈ bag (up e) ∧ i ∈ bag (dn e))
    (cover : ∀ s, fourierCoeff f s ≠ 0 → ∃ w, s ⊆ bag w)
    (r : ι → ℝ) (D : ℝ) (cost : ∀ w, (∑ i ∈ bag w, r i ^ 2) ≤ D) :
    (∑ i, fourierCoeff f {i} * r i) ^ 2 ≤ D := by
  classical
  let lo (e : E) := Finset.univ.filter (fun i => ∃ w, below e w ∧ i ∈ bag w)
  let hi (e : E) := Finset.univ.filter (fun i => ∃ w, ¬ below e w ∧ i ∈ bag w)
  have low (e i) : i ∈ lo e ↔ ∃ w, below e w ∧ i ∈ bag w := by simp [lo]
  have high (e i) : i ∈ hi e ↔ ∃ w, ¬ below e w ∧ i ∈ bag w := by simp [hi]
  have sep (e i) (h : i ∈ lo e ∩ hi e) : i ∈ bag (up e) ∧ i ∈ bag (dn e) := by
    obtain ⟨hl,hh⟩ := Finset.mem_inter.mp h
    obtain ⟨u,hu,hiu⟩ := (low e i).mp hl
    obtain ⟨v,hv,hiv⟩ := (high e i).mp hh
    exact running e u v i hu hv hiu hiv
  have cert : ∃ sink : Cube ι → V, ∀ x y, Ag (bag (sink x)) x y →
      sink x = sink y ∧ f x = f y := by
    apply cut_partition hb up dn bag lo hi count distinct
    · intro e s hs
      obtain ⟨w,hw⟩ := cover s hs
      by_cases h : below e w
      · exact Or.inl (fun i hi' => (low e i).mpr ⟨w,h,hw hi'⟩)
      · exact Or.inr (fun i hi' => (high e i).mpr ⟨w,h,hw hi'⟩)
    · exact fun e i h => (sep e i h).1
    · exact fun e i h => (sep e i h).2
    · intro e d ne eq i h
      obtain ⟨w,hw,hiw⟩ := (low d i).mp h
      exact (high e i).mpr ⟨w,siblings e d ne eq w hw,hiw⟩
    · intro e d eq i h
      obtain ⟨w,hw,hiw⟩ := (high d i).mp h
      exact (high e i).mpr ⟨w,fun he => hw (nested e d eq w he),hiw⟩
    · intro v i hbv
      by_cases h : ∀ s, fourierCoeff f s ≠ 0 → i ∉ s
      · exact Or.inl h
      right
      push Not at h
      obtain ⟨s,hs,his⟩ := h
      obtain ⟨w,hw⟩ := cover s hs
      have hiw : i ∈ bag w := hw his
      have hne : v ≠ w := by rintro rfl; exact hbv hiw
      obtain ⟨e, ⟨eq,he⟩ | ⟨eq,he⟩⟩ := firstEdge v w hne
      · refine ⟨e, Or.inl ⟨eq, ?_⟩⟩
        intro hh
        apply hbv
        rw [eq]
        exact (sep e i (Finset.mem_inter.mpr ⟨(low e i).mpr ⟨w,he,hiw⟩,hh⟩)).1
      · refine ⟨e, Or.inr ⟨eq, ?_⟩⟩
        intro hl
        apply hbv
        rw [eq]
        exact (sep e i (Finset.mem_inter.mpr ⟨hl,(high e i).mpr ⟨w,he,hiw⟩⟩)).2
  obtain ⟨sink,h⟩ := cert
  exact SinkCylinder.weighted_bound hb (fun x => bag (sink x))
    (fun x y ha => ⟨congrArg bag (h x y ha).1, (h x y ha).2⟩) r D (fun x => cost (sink x))

theorem three_bag_weighted {f : Cube ι → ℝ} (hb : IsBoolean f)
    (a m c : Finset ι) (join : a ∩ c ⊆ m)
    (cover : ∀ s, fourierCoeff f s ≠ 0 → s ⊆ a ∨ s ⊆ m ∨ s ⊆ c)
    (r : ι → ℝ) (D : ℝ) (ha : (∑ i ∈ a, r i ^ 2) ≤ D)
    (hm : (∑ i ∈ m, r i ^ 2) ≤ D) (hc : (∑ i ∈ c, r i ^ 2) ≤ D) :
    (∑ i, fourierCoeff f {i} * r i) ^ 2 ≤ D := by
  let bag : Fin 3 → Finset ι := ![a,m,c]
  let up : Fin 2 → Fin 3 := fun _ => 1
  let dn : Fin 2 → Fin 3 := ![0,2]
  let below (e : Fin 2) (w : Fin 3) := w = dn e
  have hd : Function.Injective dn := by
    intro e d h
    fin_cases e <;> fin_cases d <;> first | rfl | norm_num [dn] at h
  refine tree_weighted hb up dn bag below (by decide) hd ?_ ?_ ?_ ?_ ?_ r D ?_
  · intro e d hne _ w hw hh
    exact hne (hd (hh.symm.trans hw))
  · intro e d he
    fin_cases d <;> norm_num [up,dn] at he
  · dsimp only [up, dn, below]
    decide
  · intro e u v i hu hv iu iv
    change u = dn e at hu
    subst u
    have bridge (h₁ : i ∈ a) (h₂ : i ∈ c) := join (Finset.mem_inter.mpr ⟨h₁,h₂⟩)
    fin_cases e <;> fin_cases v <;> simp_all [bag, up, dn, below] <;> exact bridge ‹_› ‹_›
  · intro s hs
    rcases cover s hs with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · intro w
    fin_cases w
    · exact ha
    · exact hm
    · exact hc

end
end CutTree
```
