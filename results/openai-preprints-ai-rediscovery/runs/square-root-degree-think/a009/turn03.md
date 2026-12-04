```lean
namespace PunctureCode

private def shift (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => v k

private def step (a : ℤ) (v : ℕ → ℤ) (k : ℕ) : ℤ :=
  v k + a * shift v k

private theorem step_comm (a b : ℤ) (v : ℕ → ℤ) :
    step a (step b v) = step b (step a v) := by
  funext k
  cases k with
  | zero => simp [step, shift]
  | succ k =>
    cases k <;> simp [step, shift] <;> ring

private def minusRow : ℕ → ℕ → ℤ
  | 0 => fun _ => 1
  | m+1 => step (-1) (minusRow m)

private def kernel : ℕ → ℕ → ℕ → ℤ
  | 0, m => minusRow m
  | p+1, m => step 1 (kernel p m)

private theorem kernel_plus (p m : ℕ) :
    kernel (p+1) m = step 1 (kernel p m) := rfl

private theorem kernel_minus (p m : ℕ) :
    kernel p (m+1) = step (-1) (kernel p m) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change step 1 (kernel p (m+1)) = step (-1) (step 1 (kernel p m))
    rw [ih]
    exact step_comm _ _ _

private def pool {ι : Type*} (u : Finset ι) (D : ι → Bool) (k : ℕ) : ℤ :=
  ∑ t ∈ u.powerset, if t.card ≤ k then ∏ i ∈ t, TileResynthesis.sgn (D i) else 0

private theorem powerset_split {ι : Type*} [DecidableEq ι] (a : ι) (u : Finset ι)
    (ha : a ∉ u) (F : Finset ι → ℤ) :
    (∑ t ∈ (insert a u).powerset, F t) =
      (∑ t ∈ u.powerset, F t) + ∑ t ∈ u.powerset, F (insert a t) := by
  classical
  have hn (t : Finset ι) (ht : t ∈ u.powerset) : a ∉ t :=
    fun h => ha (Finset.mem_powerset.mp ht h)
  have he : (insert a u).powerset = u.powerset ∪ u.powerset.image (insert a) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
    constructor
    · intro h
      by_cases h' : a ∈ t
      · right
        refine ⟨t.erase a, ?_, Finset.insert_erase h'⟩
        intro j hj
        exact (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hj))).resolve_left
          (Finset.mem_erase.mp hj).1
      · left
        intro j hj
        exact (Finset.mem_insert.mp (h hj)).resolve_left (by rintro rfl; exact h' hj)
    · rintro (h | ⟨v,h,rfl⟩)
      · exact h.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert _ h
  have hd : Disjoint u.powerset (u.powerset.image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact hn _ ht (Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (insert a) (↑u.powerset : Set (Finset ι)) := by
    intro s hs t ht h
    simpa [hn s hs, hn t ht] using congrArg (fun v : Finset ι => v.erase a) h
  rw [he, Finset.sum_union hd, Finset.sum_image hinj]

private theorem pool_insert {ι : Type*} [DecidableEq ι] (a : ι) (u : Finset ι)
    (ha : a ∉ u) (D : ι → Bool) :
    pool (insert a u) D = step (TileResynthesis.sgn (D a)) (pool u D) := by
  funext k
  let F (d : ℕ) (t : Finset ι) : ℤ :=
    if t.card ≤ d then ∏ i ∈ t, TileResynthesis.sgn (D i) else 0
  have hn (t : Finset ι) (ht : t ∈ u.powerset) : a ∉ t :=
    fun h => ha (Finset.mem_powerset.mp ht h)
  change (∑ t ∈ (insert a u).powerset, F k t) =
    (∑ t ∈ u.powerset, F k t) + TileResynthesis.sgn (D a) * shift (pool u D) k
  rw [powerset_split a u ha]
  congr 1
  cases k with
  | zero =>
    rw [show shift (pool u D) 0 = 0 from rfl, mul_zero]
    apply Finset.sum_eq_zero
    intro t ht
    simp [F, Finset.card_insert_of_notMem (hn t ht)]
  | succ k =>
    change (∑ t ∈ u.powerset, F (k+1) (insert a t)) =
      TileResynthesis.sgn (D a) * ∑ t ∈ u.powerset, F k t
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : t.card ≤ k <;>
      simp [F, Finset.card_insert_of_notMem (hn t ht), hn t ht, h]

private theorem pool_eval {ι : Type*} [DecidableEq ι] (u : Finset ι) (D : ι → Bool) :
    pool u D = kernel (u.filter (fun i => D i = false)).card
      (u.filter (fun i => D i = true)).card := by
  induction u using Finset.induction_on with
  | empty =>
    funext k
    simp [pool, kernel, minusRow]
  | @insert a u ha ih =>
    rw [pool_insert a u ha, ih]
    cases h : D a <;>
      simp [Finset.filter_insert, h, ha, TileResynthesis.sgn, kernel_plus, kernel_minus]

def distance (x y : Cube (Fin 14)) : ℕ :=
  (Finset.univ.filter (fun i => (x i != y i) = true)).card

def weight (w : ℕ) : ℤ :=
  if w = 0 then 2477 else if w = 1 then 429 else if w ≤ 3 then -33
  else if w ≤ 5 then 9 else if w ≤ 7 then -5 else if w ≤ 9 then 5
  else if w ≤ 11 then -9 else if w ≤ 13 then 33 else -429

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem kernel_table :
    ∀ w : Fin 15, kernel (14-w.val) w.val 7 = 4 * weight w.val := by decide

private def masks14 : Finset (Finset (Fin 14)) :=
  Finset.univ.filter fun s => s.card ≤ 7

private theorem kernel_identity (x y : Cube (Fin 14)) :
    (∑ s ∈ masks14, character s x * character s y) =
      4 * (weight (distance x y) : ℝ) := by
  classical
  let D (i : Fin 14) := x i != y i
  have he (s : Finset (Fin 14)) :
      ((∏ i ∈ s, TileResynthesis.sgn (D i) : ℤ) : ℝ) = character s x * character s y := by
    simp only [Int.cast_prod, character, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases hx : x i <;> cases hy : y i <;> norm_num [D, TileResynthesis.sgn, sign, hx, hy]
  have hcast : ((pool Finset.univ D 7 : ℤ) : ℝ) =
      ∑ s ∈ masks14, character s x * character s y := by
    rw [pool, Finset.powerset_univ, Int.cast_sum, masks14, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t.card ≤ 7
    · simpa only [if_pos h] using he t
    · simp [h]
  have hw : (Finset.univ.filter (fun i => D i = true)).card = distance x y := rfl
  have hcomp : Finset.univ.filter (fun i => D i = false) =
      (Finset.univ.filter (fun i => D i = true))ᶜ := by
    ext i
    cases h : D i <;> simp [h]
  have hc : (Finset.univ.filter (fun i => D i = false)).card = 14 - distance x y := by
    rw [hcomp, Finset.card_compl, hw]
    rfl
  have hle : distance x y ≤ 14 := by
    simpa only [hw, Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter (fun i => D i = true))
  have hh := kernel_table ⟨distance x y, by omega⟩
  rw [← hcast, pool_eval, hc, hw]
  exact_mod_cast hh

noncomputable def trunc (H : Cube (Fin 14) → ℝ) (x : Cube (Fin 14)) : ℝ :=
  ∑ s ∈ masks14, fourierCoeff H s * character s x

private theorem coeff14 (H : Cube (Fin 14) → ℝ) (s : Finset (Fin 14)) :
    fourierCoeff H s = (1/16384 : ℝ) * ∑ y, H y * character s y := by
  classical
  have hc : (Fintype.card (Cube (Fin 14)) : ℝ) = 16384 := by norm_num [Cube]
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin 14))), average, hc, one_div]

private theorem trunc_formula (H : Cube (Fin 14) → ℝ) (x : Cube (Fin 14)) :
    trunc H x = (1/4096 : ℝ) * ∑ y, H y * (weight (distance y x) : ℝ) := by
  classical
  calc
    _ = ∑ s ∈ masks14, (1/16384 : ℝ) *
          ∑ y, H y * (character s y * character s x) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [coeff14, mul_assoc, Finset.sum_mul]
      simp only [mul_assoc]
    _ = (1/16384 : ℝ) * ∑ y, H y * ∑ s ∈ masks14, character s y * character s x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [kernel_identity]
      have h (y : Cube (Fin 14)) : H y * (4 * (weight (distance y x) : ℝ)) =
          4 * (H y * (weight (distance y x) : ℝ)) := by ring
      simp_rw [h]
      rw [← Finset.mul_sum]
      ring

def row (b : Cube (Fin 14) → Bool) (x : Cube (Fin 14)) : ℤ :=
  ∑ y, if b y then weight (distance y x) else 0

def merit (y : Cube (Fin 14)) : ℤ :=
  1 + (∑ i, TileResynthesis.sgn (y i)) + ∏ i, TileResynthesis.sgn (y i)

def loss (b : Cube (Fin 14) → Bool) : ℤ :=
  ∑ y, if b y then merit y else 0

private theorem cast_sgn (b : Bool) : (TileResynthesis.sgn b : ℝ) = sign b := by
  cases b <;> norm_num [TileResynthesis.sgn, sign]

private theorem obj_formula (H : Cube (Fin 14) → ℝ) :
    fourierCoeff H ∅ + singletonSum H + fourierCoeff H Finset.univ =
      (1/16384 : ℝ) * ∑ y, H y * (merit y : ℝ) := by
  classical
  have hs : singletonSum H = (1/16384 : ℝ) * ∑ y, H y * ∑ i, sign (y i) := by
    simp only [singletonSum, coeff14, character, Finset.prod_singleton]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hs, coeff14 H ∅, coeff14 H Finset.univ, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply congrArg ((1/16384 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro y _
  simp [merit, character, cast_sgn, mul_add]

private theorem one_coeff (s : Finset (Fin 14)) :
    fourierCoeff (fun _ : Cube (Fin 14) => 1) s = if ∅ = s then 1 else 0 := by
  have e : (fun _ : Cube (Fin 14) => (1:ℝ)) = character (∅ : Finset (Fin 14)) := by
    funext y
    simp [character]
  rw [e, pack_coeff_ch]

private theorem signed_sum (b : Cube (Fin 14) → Bool) (w : Cube (Fin 14) → ℤ) :
    (∑ y, sign (b y) * (w y : ℝ)) =
      (∑ y, (w y : ℝ)) - 2 * ((∑ y, if b y then w y else 0 : ℤ) : ℝ) := by
  rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  cases h : b y <;> simp [h, sign] <;> ring

private theorem signed_trunc (b : Cube (Fin 14) → Bool) (x : Cube (Fin 14)) :
    trunc (fun y => sign (b y)) x = 1 - (row b x : ℝ)/2048 := by
  have hm := trunc_formula (fun _ => 1) x
  simp [trunc, one_coeff, ite_mul, masks14, character] at hm
  rw [trunc_formula, signed_sum b (fun y => weight (distance y x))]
  unfold row
  linarith only [hm]

private theorem signed_objective (b : Cube (Fin 14) → Bool) :
    let H := fun y => sign (b y)
    fourierCoeff H ∅ + singletonSum H + fourierCoeff H Finset.univ =
      1 - (loss b : ℝ)/8192 := by
  dsimp only
  have hn : (∅ : Finset (Fin 14)) ≠ Finset.univ := by decide
  have hm := obj_formula (fun _ => 1)
  simp [singletonSum, one_coeff, hn] at hm
  rw [obj_formula, signed_sum b merit]
  unfold loss
  linarith only [hm]

/-- The fourteen-bit seed test as a binary modular feasibility problem.
The rows are translates of one integer vector; there are no real variables
or unknown Fourier coefficients in the test on the right. -/
theorem punctured_seed_test (b : Cube (Fin 14) → Bool) :
    let H := fun y => sign (b y)
    ((∀ x, ∃ z : ℤ,
        (∑ s ∈ (Finset.univ.filter fun s : Finset (Fin 14) => s.card ≤ 7),
          fourierCoeff H s * character s x) = (z : ℝ)) ∧
      85/32 ≤ fourierCoeff H ∅ + singletonSum H + fourierCoeff H Finset.univ) ↔
    ((∀ x, (2048 : ℤ) ∣ row b x) ∧ loss b ≤ -13568) := by
  change ((∀ x, ∃ z : ℤ, trunc (fun y => sign (b y)) x = (z : ℝ)) ∧ _) ↔ _
  rw [signed_objective b]
  constructor
  · rintro ⟨hi, hL⟩
    constructor
    · intro x
      obtain ⟨z,hz⟩ := hi x
      rw [signed_trunc] at hz
      refine ⟨1-z, ?_⟩
      exact_mod_cast (show (row b x : ℝ) = 2048*(1-(z : ℝ)) by linarith only [hz])
    · exact_mod_cast (show (loss b : ℝ) ≤ -13568 by linarith only [hL])
  · rintro ⟨hr, hL⟩
    constructor
    · intro x
      obtain ⟨z,hz⟩ := hr x
      refine ⟨1-z, ?_⟩
      rw [signed_trunc, hz]
      push_cast
      ring
    · have h : (loss b : ℝ) ≤ -13568 := by exact_mod_cast hL
      linarith only [h]

end PunctureCode
```
