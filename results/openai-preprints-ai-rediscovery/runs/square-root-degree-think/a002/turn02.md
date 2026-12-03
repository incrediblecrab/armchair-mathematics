```lean
namespace GateLottery

open scoped Classical

noncomputable def curve {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (z : ℝ) : ℝ :=
  ∑ s : Finset ι, fourierCoeff f s * z ^ s.card

structure Lottery where
  I : Type
  A : Type
  [fi : Fintype I]
  [fa : Fintype A]
  w : A → ℝ
  nonneg : ∀ a, 0 ≤ w a
  mass : ∑ a, w a = 1
  bit : A → Cube I → Bool

attribute [instance] Lottery.fi Lottery.fa

def Realizes (d : ℕ) (H : ℝ → ℝ) : Prop :=
  ∃ L : Lottery,
    (∀ a, fourierDegree (fun x => sign (L.bit a x)) ≤ d) ∧
    ∀ z, H z = ∑ a, L.w a * curve (fun x => sign (L.bit a x)) z

private theorem masked {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    (∏ i, if i ∈ s then v i else 1) = ∏ i ∈ s, v i := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then v i else 1) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => if_neg hi)
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

private theorem inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have ker (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) = if y = x then c else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add]
        simp [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have b (v : Bool) : 1 + sign v * sign v = 2 := by
            cases v <;> norm_num [sign]
          simp [b, c, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! he
            exact h (funext he)
          have b (u v : Bool) (hu : u ≠ v) : 1 + sign u * sign v = 0 := by
            cases u <;> cases v <;> norm_num [sign] at *
          exact Finset.prod_eq_zero (Finset.mem_univ i) (b _ _ hi)
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι, (f y * character s y) * character s x := by
      simp only [fourierCoeff, average, c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * (∑ s, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_assoc]
    _ = c⁻¹ * (f x * c) := by simp [ker, mul_ite]
    _ = _ := by field_simp [hc]

-- Use the same cube enumeration as the one inside `fourierCoeff`, also
-- when the coordinate type is a product with its own equality instance.
@[reducible] private noncomputable def cubeEnum {ι : Type*} [Fintype ι] :
    Fintype (Cube ι) := by
  classical
  exact inferInstance

attribute [local instance 2000] cubeEnum

private def rows {ι κ : Type*} : Cube (ι × κ) ≃ (ι → Cube κ) where
  toFun x i j := x (i,j)
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private def wire {ι κ : Type*} (f : Cube ι → ℝ) (g : ι → Cube κ → Bool)
    (x : Cube (ι × κ)) : ℝ := f (fun i => g i (rows x i))

private theorem contract {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : Cube ι → ℝ) (g : ι → Cube κ → Bool) (w : ι → Cube κ → ℝ) :
    (∑ x : Cube (ι × κ), wire f g x * ∏ i, w i (rows x i)) =
      ∑ s : Finset ι, fourierCoeff f s * ∏ i,
        if i ∈ s then ∑ u, sign (g i u) * w i u else ∑ u, w i u := by
  classical
  have ch (s : Finset ι) (x : ι → Cube κ) :
      character s (fun i => g i (x i)) =
        ∏ i, if i ∈ s then sign (g i (x i)) else 1 :=
    (masked s _).symm
  calc
    _ = ∑ x : ι → Cube κ, f (fun i => g i (x i)) * ∏ i, w i (x i) :=
      rows.sum_comp _
    _ = ∑ x : ι → Cube κ, ∑ s : Finset ι,
        (fourierCoeff f s * character s (fun i => g i (x i))) * ∏ i, w i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul, inversion]
    _ = ∑ s : Finset ι, fourierCoeff f s * ∑ x : ι → Cube κ,
        ∏ i, ((if i ∈ s then sign (g i (x i)) else 1) * w i (x i)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.prod_mul_distrib, ch, mul_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      rw [← Fintype.prod_sum]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]

private def fiber {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (t : Finset (ι × κ)) (i : ι) : Finset κ :=
  Finset.univ.filter fun j => (i,j) ∈ t

private theorem count_mask {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    s.card = ∑ i : α, if i ∈ s then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem card_fibers {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Finset (ι × κ)) :
    t.card = ∑ i, (fiber t i).card := by
  rw [count_mask t, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [count_mask (fiber t i)]
  simp [fiber]

private theorem char_fibers {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Finset (ι × κ)) (x : Cube (ι × κ)) :
    character t x = ∏ i, character (fiber t i) (rows x i) := by
  unfold character
  rw [← masked t, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [← masked (fiber t i)]
  simp [fiber, rows]

private theorem unit_moment {κ : Type*} [Fintype κ] (s : Finset κ) :
    average (character s) = if s = ∅ then 1 else 0 := by
  classical
  have h : average (character s) = ∏ _j ∈ s, (0 : ℝ) := by
    simpa [CylinderCharge.density] using
      CylinderCharge.density_character (fun _ : κ => (0 : ℝ)) s
  rw [h, Finset.prod_const]
  by_cases hs : s = ∅
  · simp [hs]
  · have hn : s.card ≠ 0 := fun hh => hs (Finset.card_eq_zero.mp hh)
    simp [hs, hn]

private theorem coeff_wire {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (g : ι → Cube κ → Bool) (t : Finset (ι × κ)) :
    fourierCoeff (wire f g) t = ∑ s : Finset ι, fourierCoeff f s * ∏ i,
      if i ∈ s then fourierCoeff (fun y => sign (g i y)) (fiber t i)
      else if fiber t i = ∅ then 1 else 0 := by
  classical
  let c := (Fintype.card (Cube κ) : ℝ)⁻¹
  let w (i : ι) (y : Cube κ) := c * character (fiber t i) y
  have normC : (Fintype.card (Cube (ι × κ)) : ℝ)⁻¹ = ∏ _i : ι, c := by
    rw [Fintype.card_congr (rows : Cube (ι × κ) ≃ (ι → Cube κ))]
    simp [c, Fintype.card_pi]
  have yes (i : ι) : (∑ y, sign (g i y) * w i y) =
      fourierCoeff (fun y => sign (g i y)) (fiber t i) := by
    simp only [w, c, fourierCoeff, average, Finset.mul_sum, mul_left_comm]
  have no (i : ι) : (∑ y, w i y) = if fiber t i = ∅ then 1 else 0 := by
    simpa only [w, c, average, Finset.mul_sum] using unit_moment (fiber t i)
  calc
    _ = ∑ x : Cube (ι × κ), wire f g x * ∏ i, w i (rows x i) := by
      unfold fourierCoeff average
      rw [Finset.mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro x _
      rw [normC, char_fibers]
      simp only [w, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [contract f g w]
      simp only [yes, no]

private theorem card_bound {ι : Type*} [Fintype ι] {f : Cube ι → ℝ}
    {s : Finset ι} (hs : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

private theorem degree_wire {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (g : ι → Cube κ → Bool) {d e : ℕ}
    (hf : fourierDegree f ≤ d) (hg : ∀ i, fourierDegree (fun y => sign (g i y)) ≤ e) :
    fourierDegree (wire f g) ≤ d * e := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro t ht
  have hne := (Finset.mem_filter.mp ht).2
  by_contra! large
  apply hne
  rw [coeff_wire]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : fourierCoeff f s = 0
  · simp [hs]
  · by_contra hn
    have hp := (mul_ne_zero_iff.mp hn).2
    have each (i : ι) : (fiber t i).card ≤ if i ∈ s then e else 0 := by
      have nz : (if i ∈ s then fourierCoeff (fun y => sign (g i y)) (fiber t i)
          else if fiber t i = ∅ then 1 else 0) ≠ 0 := by
        intro hz
        exact hp (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      by_cases hi : i ∈ s
      · rw [if_pos hi] at nz ⊢
        exact (card_bound nz).trans (hg i)
      · rw [if_neg hi] at nz ⊢
        by_cases he : fiber t i = ∅ <;> simp_all
    exact (not_le_of_gt large) (calc
      t.card = ∑ i, (fiber t i).card := card_fibers t
      _ ≤ ∑ i, if i ∈ s then e else 0 := Finset.sum_le_sum fun i _ => each i
      _ = s.card * e := by rw [← Finset.sum_filter]; simp
      _ ≤ d * e := Nat.mul_le_mul_right _ ((card_bound hs).trans hf))

private noncomputable def tilt {ι : Type*} [Fintype ι] (z : ℝ) (x : Cube ι) : ℝ :=
  ∏ i, ((1 + z * sign (x i)) / 2)

private theorem tilt_mass {ι : Type*} [Fintype ι] (z : ℝ) :
    (∑ x : Cube ι, tilt z x) = 1 := by
  classical
  have bit : (∑ b : Bool, (1 + z * sign b) / 2) = 1 := by
    simp [sign] <;> ring
  unfold tilt
  rw [← Fintype.prod_sum]
  simp only [bit, Finset.prod_const_one]

private theorem tilt_curve {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (z : ℝ) :
    (∑ x : Cube ι, f x * tilt z x) = curve f z := by
  classical
  have bit₀ : (∑ b : Bool, (1 + z * sign b) / 2) = 1 := by
    simp [sign] <;> ring
  have bit₁ : (∑ b : Bool, sign b * ((1 + z * sign b) / 2)) = z := by
    simp [sign] <;> ring
  have one (s : Finset ι) : (∑ x : Cube ι, character s x * tilt z x) = z ^ s.card := by
    calc
      _ = ∑ x : Cube ι, ∏ i, ((if i ∈ s then sign (x i) else 1) *
          ((1 + z * sign (x i)) / 2)) := by
        simp only [tilt, character, Finset.prod_mul_distrib, masked]
      _ = ∏ i, ∑ b : Bool, ((if i ∈ s then sign b else 1) * ((1 + z * sign b) / 2)) := by
        rw [Fintype.prod_sum]
      _ = ∏ i, if i ∈ s then z else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ s
        · simpa only [if_pos hi] using bit₁
        · simpa only [if_neg hi, one_mul] using bit₀
      _ = _ := by rw [masked]; simp
  calc
    _ = ∑ x : Cube ι, ∑ s : Finset ι, fourierCoeff f s * (character s x * tilt z x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← inversion f x, Finset.sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, one, curve]

private theorem curve_wire {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (g : ι → Cube κ → Bool) (z : ℝ) :
    curve (wire f g) z = ∑ s : Finset ι, fourierCoeff f s *
      ∏ i ∈ s, curve (fun y => sign (g i y)) z := by
  classical
  calc
    _ = ∑ x : Cube (ι × κ), wire f g x * ∏ i, tilt z (rows x i) := by
      rw [← tilt_curve]
      simp only [tilt, Fintype.prod_prod_type, rows, Equiv.coe_fn_mk]
    _ = _ := by
      rw [contract f g (fun _ y => tilt z y)]
      simp only [tilt_mass, tilt_curve, masked]

theorem realizes_comp {d e : ℕ} {H G : ℝ → ℝ}
    (hH : Realizes d H) (hG : Realizes e G) :
    Realizes (d * e) (fun z => H (G z)) := by
  classical
  obtain ⟨L, hL, HL⟩ := hH
  obtain ⟨K, hK, HK⟩ := hG
  let wt (b : L.I → K.A) := ∏ i, K.w (b i)
  have wt_mass : ∑ b, wt b = 1 := by
    dsimp only [wt]
    rw [← Fintype.prod_sum]
    simp [K.mass]
  let M : Lottery := {
    I := L.I × K.I
    A := L.A × (L.I → K.A)
    w := fun p => L.w p.1 * wt p.2
    nonneg := fun p => mul_nonneg (L.nonneg _) (Finset.prod_nonneg fun i _ => K.nonneg _)
    mass := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, wt_mass, mul_one, L.mass]
    bit := fun p x => L.bit p.1 (fun i => K.bit (p.2 i) (rows x i)) }
  refine ⟨M, ?_, ?_⟩
  · rintro ⟨a,b⟩
    exact degree_wire (fun x => sign (L.bit a x)) (fun i => K.bit (b i))
      (hL a) (fun i => hK (b i))
  · intro z
    let v (k : K.A) := curve (fun y => sign (K.bit k y)) z
    have independent (s : Finset L.I) :
        (∑ b : L.I → K.A, wt b * ∏ i ∈ s, v (b i)) = (G z)^s.card := by
      calc
        _ = ∑ b : L.I → K.A, ∏ i, (K.w (b i) * (if i ∈ s then v (b i) else 1)) := by
          simp only [wt, Finset.prod_mul_distrib, masked]
        _ = ∏ i, ∑ k : K.A, K.w k * (if i ∈ s then v k else 1) := by
          rw [Fintype.prod_sum]
        _ = ∏ i, if i ∈ s then G z else 1 := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ s
          · simp only [if_pos hi]
            exact (HK z).symm
          · simp [hi, K.mass]
        _ = _ := by rw [masked]; simp
    change H (G z) = ∑ p : L.A × (L.I → K.A), (L.w p.1 * wt p.2) *
      curve (wire (fun x => sign (L.bit p.1 x)) (fun i => K.bit (p.2 i))) z
    rw [HL (G z), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    symm
    simp only [curve_wire, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold curve
    apply Finset.sum_congr rfl
    intro s _
    have h := congrArg (fun r : ℝ => fourierCoeff (fun x => sign (L.bit a x)) s * r)
      (independent s)
    simpa only [v, Finset.mul_sum, mul_left_comm, curve] using h

end GateLottery
```
