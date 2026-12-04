```lean
namespace ParitySlice

set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def up (s : Finset ι) : Finset (Option ι) :=
  s.map ⟨Option.some, fun _ _ h => Option.some.inj h⟩

def toggle (s t : Finset ι) : Finset ι := (s \ t) ∪ (t \ s)

private def put (x : Cube ι) (b : Bool) : Cube (Option ι)
  | none => b
  | some i => x i

private def splitCube (ι : Type*) : (Cube ι × Bool) ≃ Cube (Option ι) where
  toFun p := put p.1 p.2
  invFun x := (fun i => x (some i), x none)
  left_inv p := by cases p; rfl
  right_inv x := by funext i; cases i <;> rfl

private theorem avg_split (v : Cube (Option ι) → ℝ) :
    average v = (2 * (Fintype.card (Cube ι) : ℝ))⁻¹ *
      ∑ x : Cube ι, (v (put x false) + v (put x true)) := by
  classical
  have hc : Fintype.card (Cube (Option ι)) = Fintype.card (Cube ι) * 2 := by
    calc
      _ = Fintype.card (Cube ι × Bool) := Fintype.card_congr (splitCube ι).symm
      _ = _ := by simp
  unfold average
  rw [hc, ← (splitCube ι).sum_comp v, Fintype.sum_prod_type]
  simp [splitCube, mul_comm, add_comm]

private theorem char_up (s : Finset ι) (x : Cube ι) (b : Bool) :
    character (up s) (put x b) = character s x := by
  simp only [character, up, Finset.prod_map] <;> rfl

private theorem char_none (s : Finset ι) (x : Cube ι) (b : Bool) :
    character (insert none (up s)) (put x b) = sign b * character s x := by
  classical
  have hn : (none : Option ι) ∉ up s := by simp [up, Finset.mem_map]
  calc
    _ = sign b * character (up s) (put x b) := by simp [character, hn, put]
    _ = _ := by rw [char_up]

private theorem char_full (s : Finset ι) (x : Cube ι) :
    character s x = ∏ i, (if i ∈ s then sign (x i) else 1) := by
  symm
  calc
    _ = ∏ i ∈ s, (if i ∈ s then sign (x i) else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      exact if_neg hi
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem char_toggle (s t : Finset ι) (x : Cube ι) :
    character (toggle s t) x = character s x * character t x := by
  simp only [char_full, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [toggle, hs, ht, sign_sq]

private theorem char_sign (s : Finset ι) (x : Cube ι) :
    character s x = -1 ∨ character s x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert i s hi ih =>
    rw [show character (insert i s) x = sign (x i) * character s x by
      simp [character, hi]]
    rcases ih with h | h <;> rw [h] <;> cases x i <;> norm_num [sign]

private def flipBit (b a : Bool) : Bool := if b then !a else a

private theorem sign_flip (a b : Bool) :
    sign (flipBit a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [flipBit, sign]

private noncomputable def parityBit (t : Finset ι) (x : Cube ι) : Bool := by
  classical
  exact decide (character t x = -1)

private theorem sign_parity (t : Finset ι) (x : Cube ι) :
    sign (parityBit t x) = character t x := by
  rcases char_sign t x with h | h <;> norm_num [parityBit, sign, h]

noncomputable def slice (f : Cube (Option ι) → ℝ) (t : Finset ι) (b : Bool)
    (x : Cube ι) : ℝ :=
  f (put x (flipBit b (parityBit t x)))

private theorem merge_halves (c u v z w : ℝ) (hc : c ≠ 0) (he : u + w*v = 2*z) :
    c⁻¹*z = (2*c)⁻¹*u + w*((2*c)⁻¹*v) := by
  calc
    _ = (2*c)⁻¹*(2*z) := by field_simp [hc] <;> ring
    _ = _ := by rw [← he]; ring

theorem slice_coeff (f : Cube (Option ι) → ℝ) (t s : Finset ι) (b : Bool) :
    fourierCoeff (slice f t b) s =
      fourierCoeff f (up s) +
        sign b * fourierCoeff f (insert none (up (toggle s t))) := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let A (x : Cube ι) :=
    f (put x false) * character s x + f (put x true) * character s x
  let B (x : Cube ι) :=
    f (put x false) * (sign false * character (toggle s t) x) +
    f (put x true) * (sign true * character (toggle s t) x)
  have ha : fourierCoeff f (up s) = (2*c)⁻¹ * ∑ x, A x := by
    change average (fun x : Cube (Option ι) => f x * character (up s) x) = _
    simpa only [char_up, A, c] using
      (avg_split (ι := ι) (fun x : Cube (Option ι) => f x * character (up s) x))
  have hb : fourierCoeff f (insert none (up (toggle s t))) =
      (2*c)⁻¹ * ∑ x, B x := by
    change average (fun x : Cube (Option ι) =>
      f x * character (insert none (up (toggle s t))) x) = _
    simpa only [char_none, B, c] using
      (avg_split (ι := ι) (fun x : Cube (Option ι) =>
        f x * character (insert none (up (toggle s t))) x))
  have point (x : Cube ι) :
      A x + sign b * B x = 2 * (slice f t b x * character s x) := by
    dsimp only [A, B, slice]
    simp only [char_toggle, ← sign_parity t x]
    cases b <;> cases h : parityBit t x <;> norm_num [flipBit, sign] <;> ring
  have he : (∑ x, A x) + sign b * (∑ x, B x) =
      2 * ∑ x, slice f t b x * character s x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => point x
  rw [ha, hb]
  exact merge_halves c _ _ _ (sign b) hc he

private def translate (r : Cube ι) : Cube ι ≃ Cube ι where
  toFun x i := flipBit (r i) (x i)
  invFun x i := flipBit (r i) (x i)
  left_inv x := by
    funext i
    change flipBit (r i) (flipBit (r i) (x i)) = x i
    cases r i <;> cases x i <;> rfl
  right_inv x := by
    funext i
    change flipBit (r i) (flipBit (r i) (x i)) = x i
    cases r i <;> cases x i <;> rfl

private theorem average_transport {α : Type*} [Fintype α] (e : α ≃ α)
    (F G : α → ℝ) (w : ℝ) (h : ∀ x, F x = w * G (e x)) :
    average F = w * average G := by
  classical
  unfold average
  simp only [h, ← Finset.mul_sum, e.sum_comp G]
  ring

private theorem coeff_translate (g : Cube ι → ℝ) (r : Cube ι) (s : Finset ι) :
    fourierCoeff (fun x => g (translate r x)) s = character s r * fourierCoeff g s := by
  classical
  have h (x : Cube ι) :
      character s (translate r x) = character s r * character s x := by
    simp only [character, translate, Equiv.coe_fn_mk, sign_flip, Finset.prod_mul_distrib]
  apply average_transport (translate r)
    (fun x : Cube ι => g (translate r x) * character s x)
    (fun x : Cube ι => g x * character s x) (character s r)
  intro x
  change g (translate r x) * character s x =
    character s r * (g (translate r x) * character s (translate r x))
  rw [h]
  rcases char_sign s r with e | e <;> rw [e] <;> ring

private theorem diamond (a b : ℝ) : |a+b| + |a-b| = 2 * max |a| |b| := by
  have v (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
    split_ifs with h
    · exact abs_of_nonneg h
    · exact abs_of_neg (lt_of_not_ge h)
  simp only [v, max_def]
  split_ifs <;> linarith

theorem parity_slice_minor (f : Cube (Option ι) → ℝ) (hf : IsBoolean f)
    (t : Finset ι) (d : ℕ)
    (cap : ∀ s : Finset ι, d < s.card →
      fourierCoeff f (up s) = 0 ∧
      fourierCoeff f (insert none (up (toggle s t))) = 0) :
    ∃ g : Cube ι → ℝ, IsBoolean g ∧ fourierDegree g ≤ d ∧
      (∑ i : ι, max |fourierCoeff f (up {i})|
        |fourierCoeff f (insert none (up (toggle {i} t)))|) ≤ singletonSum g := by
  classical
  let V (b : Bool) := ∑ i : ι, |fourierCoeff (slice f t b) {i}|
  let M := ∑ i : ι, max |fourierCoeff f (up {i})|
    |fourierCoeff f (insert none (up (toggle {i} t)))|
  have he : V false + V true = 2 * M := by
    dsimp only [V, M]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [slice_coeff, show sign false = 1 by rfl, show sign true = -1 by rfl,
      one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact diamond _ _
  have good : ∃ b : Bool, M ≤ V b := by
    by_cases h : M ≤ V false
    · exact ⟨false, h⟩
    · exact ⟨true, by linarith⟩
  obtain ⟨b, hb⟩ := good
  let u := slice f t b
  let r : Cube ι := fun i => decide (fourierCoeff u {i} < 0)
  refine ⟨fun x => u (translate r x), (fun x => hf _), ?_, ?_⟩
  · unfold fourierDegree
    apply Finset.sup_le
    intro s hs
    apply le_of_not_gt
    intro h
    apply (Finset.mem_filter.mp hs).2
    obtain ⟨h₁,h₂⟩ := cap s h
    simp only [coeff_translate, u, slice_coeff, h₁, h₂, mul_zero, add_zero]
  · change M ≤ ∑ i : ι, fourierCoeff (fun x => u (translate r x)) {i}
    apply hb.trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    change |fourierCoeff u {i}| = _
    rw [coeff_translate]
    by_cases h : fourierCoeff u {i} < 0
    · simp [character, r, sign, h, abs_of_neg h]
    · simp [character, r, sign, h, abs_of_nonneg (le_of_not_gt h)]

private theorem zero_above_degree {κ : Type*} [Fintype κ] (f : Cube κ → ℝ)
    (s : Finset κ) (hs : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  classical
  by_contra hn
  have hle : s.card ≤ fourierDegree f := by
    unfold fourierDegree
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hn⟩)
  exact (not_lt_of_ge hle) hs

/-- Identifying two inputs needs no hypothesis on the top Fourier levels. -/
theorem pair_slice_minor (f : Cube (Option ι) → ℝ) (hf : IsBoolean f) (j : ι) :
    ∃ g : Cube ι → ℝ, IsBoolean g ∧ fourierDegree g ≤ fourierDegree f ∧
      (∑ i : ι, max |fourierCoeff f (up {i})|
        |fourierCoeff f (insert none (up (toggle {i} {j})))|) ≤ singletonSum g := by
  classical
  apply parity_slice_minor f hf {j} (fourierDegree f)
  intro s hs
  constructor
  · apply zero_above_degree
    simpa only [up, Finset.card_map] using hs
  · apply zero_above_degree
    have sub : s ⊆ (toggle s {j}) ∪ {j} := by
      intro i hi
      by_cases h : i = j <;> simp [toggle, hi, h]
    have size : s.card ≤ (toggle s {j}).card + 1 := by
      simpa only [Finset.card_singleton] using
        (Finset.card_le_card sub).trans (Finset.card_union_le (toggle s {j}) {j})
    have hn : (none : Option ι) ∉ up (toggle s {j}) := by simp [up, Finset.mem_map]
    calc
      fourierDegree f < s.card := hs
      _ ≤ (toggle s {j}).card + 1 := size
      _ = (up (toggle s {j})).card + 1 := by simp [up]
      _ = (insert none (up (toggle s {j}))).card := by simp [hn]

end ParitySlice
```
