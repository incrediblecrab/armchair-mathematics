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
      calc
        _ = ∏ i, ∑ u : Cube κ, (if i ∈ s then sign (g i u) else 1) * w i u := by
          rw [Fintype.prod_sum]
        _ = _ := by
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
  calc
    _ = ∏ _i : ι, ∑ b : Bool, (1 + z * sign b) / 2 := by
      unfold tilt
      rw [Fintype.prod_sum]
    _ = _ := by simp only [bit, Finset.prod_const_one]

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

private theorem deriv_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (u : ι → ℝ) (x : ℝ) (h : ∀ i, HasDerivAt (g i) (u i) x) :
    HasDerivAt (fun z => ∑ i ∈ s, g i z) (∑ i ∈ s, u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasDerivAt_const x (0 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hh := (h i).add ih
    first
    | exact hh
    | convert hh using 1 <;> rfl
    | simpa only [Pi.add_def] using hh

private theorem ones {ι : Type*} [Fintype ι] (a : Finset ι → ℝ) :
    (∑ s : Finset ι, if s.card = 1 then a s else 0) = ∑ i, a {i} := by
  classical
  have term (s : Finset ι) :
      (if s.card = 1 then a s else 0) = ∑ i : ι, if s = {i} then a s else 0 := by
    by_cases hs : s.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
      simp
    · have h (i : ι) : s ≠ {i} := by rintro rfl; simp at hs
      simp [hs, h]
  simp only [term]
  rw [Finset.sum_comm]
  simp

theorem curve_hasDerivAt_zero {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) :
    HasDerivAt (curve f) (singletonSum f) 0 := by
  classical
  have one (s : Finset ι) : HasDerivAt (fun z : ℝ => fourierCoeff f s * z^s.card)
      (if s.card = 1 then fourierCoeff f s else 0) 0 := by
    have h := (hasDerivAt_pow s.card (0 : ℝ)).const_mul (fourierCoeff f s)
    by_cases hz : s.card = 0
    · simpa [hz] using h
    by_cases hn : s.card = 1
    · simpa [hn] using h
    have hp : s.card - 1 ≠ 0 := by omega
    simpa [hp, hn] using h
  unfold curve singletonSum
  rw [← ones (fourierCoeff f)]
  exact deriv_sum Finset.univ _ _ 0 one

private theorem reindex_bound {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ n : ℕ, ∀ g : Cube (Fin n) → ℝ, IsBoolean g →
      singletonSum g ≤ B * Real.sqrt (fourierDegree g))
    {ι : Type} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f) :
    singletonSum f ≤ B * Real.sqrt (fourierDegree f) := by
  classical
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let E : Cube (Fin n) ≃ Cube ι := {
    toFun := fun x i => x (e i)
    invFun := fun x j => x (e.symm j)
    left_inv := fun x => by funext j; simp
    right_inv := fun x => by funext i; simp }
  let g : Cube (Fin n) → ℝ := fun x => f (E x)
  have coeff (s : Finset ι) : fourierCoeff g (s.map e.toEmbedding) = fourierCoeff f s := by
    unfold fourierCoeff average
    rw [Fintype.card_congr E]
    congr 1
    calc
      _ = ∑ x : Cube (Fin n), f (E x) * character s (E x) := by
        simp [g, E, character]
      _ = _ := E.sum_comp (fun x => f x * character s x)
  have hd : fourierDegree g ≤ fourierDegree f := by
    unfold fourierDegree g
    apply Finset.sup_le
    intro t ht
    have hg : fourierCoeff g t ≠ 0 := (Finset.mem_filter.mp ht).2
    have back : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
      ext j
      simp
    have h := coeff (t.map e.symm.toEmbedding)
    rw [back] at h
    have hb : (t.map e.symm.toEmbedding).card ≤ fourierDegree f :=
      card_bound (f := f) (s := t.map e.symm.toEmbedding) (h ▸ hg)
    rw [Finset.card_map] at hb
    change t.card ≤ fourierDegree f
    exact hb
  have hs : singletonSum f = singletonSum g := by
    calc
      _ = ∑ i : ι, fourierCoeff g {e i} := by
        apply Finset.sum_congr rfl
        intro i _
        simpa using (coeff {i}).symm
      _ = _ := e.sum_comp (fun j => fourierCoeff g {j})
  rw [hs]
  exact (bound n g (fun x => hf (E x))).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hd)) hB)

theorem lottery_bound_of_P (hP : P) :
    ∃ B : ℝ, ∀ {d : ℕ} {H : ℝ → ℝ}, Realizes d H → deriv H 0 ≤ B * Real.sqrt d := by
  classical
  obtain ⟨C, hC⟩ := hP
  refine ⟨|C|, ?_⟩
  intro d H h
  obtain ⟨L, hd, he⟩ := h
  let f (a : L.A) (x : Cube L.I) := sign (L.bit a x)
  have each (a : L.A) : singletonSum (f a) ≤ |C| * Real.sqrt d := by
    have hf : IsBoolean (f a) := by
      intro x
      cases h : L.bit a x <;> simp [f, h, sign]
    apply (reindex_bound (abs_nonneg C) (fun n g hg => (hC n g hg).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))) (f a) hf).trans
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hd a)) (abs_nonneg _)
  have eqH : H = fun z => ∑ a, L.w a * curve (f a) z := funext he
  have dh : HasDerivAt H (∑ a, L.w a * singletonSum (f a)) 0 := by
    rw [eqH]
    exact deriv_sum Finset.univ _ _ 0 fun a => (curve_hasDerivAt_zero (f a)).const_mul (L.w a)
  rw [dh.deriv]
  calc
    _ ≤ ∑ a, L.w a * (|C| * Real.sqrt d) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (each a) (L.nonneg a)
    _ = _ := by rw [← Finset.sum_mul, L.mass, one_mul]

theorem affine_seed (t : ℝ) (ht : |t| ≤ 1) :
    Realizes 1 (fun z => t + (1-|t|)*z) := by
  classical
  let L : Lottery := {
    I := Unit
    A := Bool
    w := fun a => if a then |t| else 1-|t|
    nonneg := by intro a; cases a; exact sub_nonneg.mpr ht; exact abs_nonneg _
    mass := by simp [Fintype.sum_bool] <;> ring
    bit := fun a x => if a then decide (t < 0) else x () }
  let E : Bool ≃ Cube Unit := {
    toFun := fun b _ => b
    invFun := fun x => x ()
    left_inv := fun _ => rfl
    right_inv := fun x => by funext i; cases i; rfl }
  have basis (b : Cube Unit → Bool) (z : ℝ) :
      curve (fun x => sign (b x)) z =
        ∑ u : Bool, sign (b (fun _ => u)) * ((1 + z*sign u)/2) := by
    rw [← tilt_curve]
    symm
    calc
      _ = ∑ u : Bool, (fun x : Cube Unit => sign (b x) * tilt z x) (E u) := by
        simp [E, tilt]
      _ = _ := by
        have h := E.sum_comp (fun x : Cube Unit => sign (b x) * tilt z x)
        first
        | exact h
        | convert h using 1 <;> exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  refine ⟨L, ?_, ?_⟩
  · intro a
    change fourierDegree (fun x : Cube Unit => sign (if a then decide (t < 0) else x ())) ≤ 1
    unfold fourierDegree
    apply Finset.sup_le
    intro s _
    simpa using Finset.card_le_univ s
  · intro z
    change t + (1-|t|)*z = ∑ a : Bool, (if a then |t| else 1-|t|) *
      curve (fun x : Cube Unit => sign (if a then decide (t < 0) else x ())) z
    simp only [basis, Fintype.sum_bool]
    by_cases hn : t < 0
    · simp [sign, hn, abs_of_neg hn] <;> ring
    · simp [sign, hn, abs_of_nonneg (le_of_not_gt hn)] <;> ring

/-- Only the mean curve must have the supercritical fixed point. Each gate
in the lottery must be Boolean and satisfy the degree cap individually. -/
theorem notP_of_lottery_fixed_point {d : ℕ} {H : ℝ → ℝ} {t v : ℝ}
    (hH : Realizes d H) (ht : |t| < 1) (hf : H t = t)
    (hv : HasDerivAt H v t) (gap : (d : ℝ) < v*v) : ¬ P := by
  intro hP
  obtain ⟨B, hB⟩ := lottery_bound_of_P hP
  let a := 1-|t|
  have ha : 0 < a := sub_pos.mpr ht
  have outer : HasDerivAt H v (H t) := by rwa [hf]
  have double : HasDerivAt (fun z => H (H z)) (v*v) t := outer.comp t hv
  have chain (k : ℕ) : ∃ G : ℝ → ℝ, Realizes ((d*d)^k) G ∧ G 0 = t ∧
      HasDerivAt G (a * (v*v)^k) 0 := by
    induction k with
    | zero =>
      refine ⟨fun z => t + a*z, by simpa [a] using affine_seed t ht.le, by simp, ?_⟩
      have hm : HasDerivAt (fun z : ℝ => a*z) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      first
      | simpa using hm
      | simp only [pow_zero, mul_one]
        have hh := (hasDerivAt_const (0 : ℝ) t).add hm
        rw [zero_add] at hh
        exact hh
    | succ k ih =>
      obtain ⟨G, hG, G0, G'⟩ := ih
      refine ⟨fun z => H (H (G z)), ?_, by simp [G0, hf], ?_⟩
      · simpa only [pow_succ, Nat.mul_comm ((d*d)^k) (d*d)] using
          realizes_comp (realizes_comp hH hH) hG
      · have atG : HasDerivAt (fun z => H (H z)) (v*v) (G 0) := by rwa [G0]
        simpa only [Function.comp_def, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
          atG.comp 0 G'
  have bound (k : ℕ) : a * (v*v)^k ≤ B * (d : ℝ)^k := by
    obtain ⟨G, hG, _, G'⟩ := chain k
    have b := hB hG
    have sqr : (((d*d)^k : ℕ) : ℝ) = ((d : ℝ)^k)^2 := by
      push_cast
      rw [mul_pow]
      ring
    rwa [G'.deriv, sqr, Real.sqrt_sq (by positivity)] at b
  by_cases hd : d = 0
  · subst d
    have b := bound 1
    simp only [pow_one, Nat.cast_zero, mul_zero] at b gap
    exact (not_le_of_gt (mul_pos ha gap)) b
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    let r := (v*v)/(d : ℝ)
    have hr : 1 < r := (one_lt_div hd').mpr gap
    have lin (k : ℕ) : 1 + (k : ℝ)*(r-1) ≤ r^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        nlinarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ r by linarith),
          mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) (sq_nonneg (r-1))]
    obtain ⟨k, hk⟩ := exists_nat_gt ((B/a)/(r-1))
    have low := (div_lt_iff₀ (sub_pos.mpr hr)).mp hk
    have big : B/a < r^k := by linarith only [low, lin k]
    have cap : a * r^k ≤ B := by
      dsimp only [r]
      rw [div_pow, ← mul_div_assoc]
      exact (div_le_iff₀ (pow_pos hd' k)).mpr (bound k)
    exact (not_lt_of_ge cap) (by simpa only [mul_comm] using (div_lt_iff₀ ha).mp big)

private def antipode {ι : Type*} : Cube ι ≃ Cube ι where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; change !(!(x i)) = x i; cases x i <;> rfl
  right_inv x := by funext i; change !(!(x i)) = x i; cases x i <;> rfl

private theorem reflected_coeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (fun x => -f (antipode x)) s =
      -((-1 : ℝ)^s.card) * fourierCoeff f s := by
  classical
  have ch (x : Cube ι) : character s (antipode x) =
      (-1 : ℝ)^s.card * character s x := by
    have bit (b : Bool) : sign (!b) = (-1 : ℝ) * sign b := by
      cases b <;> norm_num [sign]
    change (∏ i ∈ s, sign (!(x i))) = _
    simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, character]
  have tr : (∑ x : Cube ι, -f (antipode x) * character s x) =
      -((-1 : ℝ)^s.card) * ∑ x : Cube ι, f x * character s x := by
    calc
      _ = ∑ x : Cube ι, -f (antipode (antipode x)) * character s (antipode x) :=
        ((antipode : Cube ι ≃ Cube ι).sum_comp
          (fun x => -f (antipode x) * character s x)).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        have hh : antipode (antipode x) = x := (antipode : Cube ι ≃ Cube ι).left_inv x
        rw [hh, ch]
        ring
  unfold fourierCoeff average
  rw [tr]
  ring

/-- Any single finite violation of the constant-one bound refutes `P`,
with no balance assumption and no parity restriction on the degree. -/
theorem P_iff_sharp : P ↔ ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  constructor
  · intro hP n f hf
    let R : Cube (Fin n) → ℝ := fun x => -f (antipode x)
    have coeff (s : Finset (Fin n)) : fourierCoeff R s =
        -((-1 : ℝ)^s.card) * fourierCoeff f s := reflected_coeff f s
    have rd : fourierDegree R ≤ fourierDegree f := by
      unfold fourierDegree
      apply Finset.sup_le
      intro s hs
      change s.card ≤ fourierDegree f
      apply card_bound
      intro hz
      exact (Finset.mem_filter.mp hs).2 (by simp [coeff, hz])
    have rs : singletonSum R = singletonSum f := by simp [singletonSum, coeff]
    have rz : curve R 0 = -curve f 0 := by
      unfold curve
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 0 <;> simp [coeff, h]
    let Q (a : Bool) : Cube (Fin n) → ℝ := if a then R else f
    have hQ (a : Bool) : IsBoolean (Q a) := by
      intro x
      cases a
      · exact hf x
      · change -f (antipode x) = -1 ∨ -f (antipode x) = 1
        rcases hf (antipode x) with h | h <;> norm_num [h]
    let L : Lottery := {
      I := Fin n
      A := Bool
      w := fun _ => 1/2
      nonneg := fun _ => by norm_num
      mass := by norm_num [Fintype.sum_bool]
      bit := fun a x => decide (Q a x = -1) }
    have repr (a : Bool) : (fun x => sign (L.bit a x)) = Q a := by
      funext x
      change sign (decide (Q a x = -1)) = Q a x
      rcases hQ a x with h | h <;> norm_num [sign, h]
    let H (z : ℝ) := (1/2 : ℝ)*curve f z + (1/2 : ℝ)*curve R z
    have hH : Realizes (fourierDegree f) H := by
      refine ⟨L, ?_, ?_⟩
      · intro a
        rw [repr a]
        cases a
        · exact le_rfl
        · exact rd
      · intro z
        change H z = ∑ a : Bool, (1/2 : ℝ) * curve (fun x => sign (L.bit a x)) z
        simp only [repr, Fintype.sum_bool]
        simp [H, Q, add_comm]
    have fix : H 0 = 0 := by
      dsimp only [H]
      rw [rz]
      ring
    have slope : HasDerivAt H (singletonSum f) 0 := by
      have h := ((curve_hasDerivAt_zero f).const_mul (1/2 : ℝ)).add
        ((curve_hasDerivAt_zero R).const_mul (1/2 : ℝ))
      rw [rs] at h
      have eq : (1/2 : ℝ)*singletonSum f + (1/2 : ℝ)*singletonSum f = singletonSum f := by ring
      rw [eq] at h
      first
      | exact h
      | convert h using 1 <;> rfl
    by_contra! large
    have gap : (fourierDegree f : ℝ) < singletonSum f * singletonSum f := by
      have hn : 0 ≤ (fourierDegree f : ℝ) := by positivity
      have hs := Real.sqrt_nonneg (fourierDegree f : ℝ)
      have hp : 0 < singletonSum f + Real.sqrt (fourierDegree f) := by linarith
      nlinarith only [Real.sq_sqrt hn, mul_pos (sub_pos.mpr large) hp]
    exact (notP_of_lottery_fixed_point hH (by norm_num : |(0 : ℝ)| < 1) fix slope gap) hP
  · intro h
    exact ⟨1, fun n f hf => by simpa only [one_mul] using h n f hf⟩

end GateLottery
```
