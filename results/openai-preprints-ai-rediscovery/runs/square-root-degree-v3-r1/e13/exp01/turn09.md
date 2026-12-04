```lean
namespace StateTransfer

abbrev Transitions (σ : Type*) (n : ℕ) := Fin n → Bool → σ → σ

def run {σ : Type*} (start : σ) :
    (n : ℕ) → Transitions σ n → Cube (Fin n) → σ
  | 0, _, _ => start
  | n+1, L, x =>
      L 0 (x 0) (run start n (fun i => L i.succ) (fun i => x i.succ))

def transfer {σ : Type*} (start : σ) :
    (n : ℕ) → Transitions σ n → Cube (Fin n) → (σ → ℤ) → ℤ
  | 0, _, _, h => h start
  | n+1, L, s, h =>
      transfer start n (fun i => L i.succ) (fun i => s i.succ)
        (fun q => h (L 0 false q) + (if s 0 then -h (L 0 true q) else h (L 0 true q)))

def spin (b : Bool) : ℤ := if b then -1 else 1

def wal {ι : Type*} [Fintype ι] (s x : Cube ι) : ℤ :=
  ∏ i, if s i then spin (x i) else 1

private def splitCube (n : ℕ) : Bool × Cube (Fin n) ≃ Cube (Fin (n+1)) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by rintro ⟨b,x⟩; rfl
  right_inv := by
    intro x
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl

private theorem split_sum (n : ℕ) (g : Cube (Fin (n+1)) → ℤ) :
    (∑ x, g x) = (∑ y, g (Fin.cons false y)) + ∑ y, g (Fin.cons true y) := by
  calc
    _ = ∑ p : Bool × Cube (Fin n), g (Fin.cons p.1 p.2) :=
      ((splitCube n).sum_comp g).symm
    _ = _ := by simp [Fintype.sum_prod_type, add_comm]

private theorem wal_cons {n : ℕ} (s : Cube (Fin (n+1))) (b : Bool) (y : Cube (Fin n)) :
    wal s (Fin.cons b y) =
      (if s 0 then spin b else 1) * wal (fun i => s i.succ) y := by
  simp [wal, Fin.prod_univ_succ]

theorem transfer_eq {σ : Type*} (start : σ) (n : ℕ) (L : Transitions σ n)
    (s : Cube (Fin n)) (h : σ → ℤ) :
    transfer start n L s h = ∑ x, wal s x * h (run start n L x) := by
  induction n generalizing h with
  | zero => simp [transfer, run, wal, Cube]
  | succ n ih =>
    rw [transfer, ih, split_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases hs : s 0 <;> simp [wal_cons, run, hs, spin] <;> ring

private theorem wal_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (x : Cube ι) :
    (wal (fun i => decide (i ∈ s)) x : ℝ) = character s x := by
  have hp : wal (fun i => decide (i ∈ s)) x = ∏ i ∈ s, spin (x i) := by
    unfold wal
    calc
      _ = ∏ i ∈ s, (if decide (i ∈ s) then spin (x i) else 1) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ s)
        intro i _ hi
        simp [hi]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [hi]
  rw [hp, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases hx : x i <;> norm_num [spin, sign, hx]

private theorem avg_change {α : Type*} (I J : Fintype α) (g : α → ℝ) :
    @average α I g = @average α J g := by
  rw [Subsingleton.elim I J]

theorem coeff_in {ι : Type*} [Fintype ι] (I : Fintype (Cube ι))
    (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = @average (Cube ι) I (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact avg_change _ _ _

theorem coeff_transfer {σ : Type*} (start : σ) (n : ℕ) (L : Transitions σ n)
    (h : σ → ℤ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => (h (run start n L x) : ℝ)) s =
      ((2 : ℝ)^n)⁻¹ * (transfer start n L (fun i => decide (i ∈ s)) h : ℝ) := by
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by
    simp [Cube, Fintype.card_pi]
  rw [coeff_in (inferInstance : Fintype (Cube (Fin n))), average, hc, transfer_eq,
    Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Int.cast_mul, wal_mem]
  exact mul_comm _ _

theorem supported_iff {σ : Type*} (start : σ) (n : ℕ) (L : Transitions σ n)
    (h : σ → ℤ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => (h (run start n L x) : ℝ)) s ≠ 0 ↔
      transfer start n L (fun i => decide (i ∈ s)) h ≠ 0 := by
  rw [coeff_transfer]
  simp

theorem uniform_transfer {σ : Type*} [Fintype σ] (n : ℕ)
    (E : Fin n → Bool → Equiv.Perm σ) (s : Cube (Fin n)) (h : σ → ℤ) :
    (∑ q, transfer q n (fun i b => E i b) s h) =
      (∏ i, if s i then (0 : ℤ) else 2) * ∑ q, h q := by
  induction n generalizing h with
  | zero => simp [transfer]
  | succ n ih =>
    let g (q : σ) := h (E 0 false q) + (if s 0 then -h (E 0 true q) else h (E 0 true q))
    have hg : (∑ q, g q) = (if s 0 then (0 : ℤ) else 2) * ∑ q, h q := by
      cases hs : s 0 <;>
        simp [g, hs, Finset.sum_add_distrib, (E 0 false).sum_comp h, (E 0 true).sum_comp h] <;>
        ring
    change (∑ q, transfer q n (fun i b => E i.succ b) (fun i => s i.succ) g) = _
    rw [ih (fun i => E i.succ) (fun i => s i.succ) g, hg, Fin.prod_univ_succ]
    ring

theorem center_nonempty {σ : Type*} [Fintype σ] [DecidableEq σ]
    (start : σ) (m : ℤ) (n : ℕ) (E : Fin n → Bool → Equiv.Perm σ)
    (s : Cube (Fin n)) (h : σ → ℤ) (hne : ∃ i, s i = true) :
    (∑ q, ((if q = start then m else 0) - 1) * transfer q n (fun i b => E i b) s h) =
      m * transfer start n (fun i b => E i b) s h := by
  obtain ⟨i,hi⟩ := hne
  have hz : (∏ j, if s j then (0 : ℤ) else 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hu := uniform_transfer n E s h
  rw [hz, zero_mul] at hu
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hu]

theorem common_mask {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (s : Finset ι)
    (outside : ∀ i ∉ s, fourierCoeff f {i} = 0) (r : ι → ℝ) :
    (∑ i, fourierCoeff f {i} * r i)^2 ≤ ∑ i ∈ s, r i^2 := by
  let d : ℝ := Fintype.card (Cube ι)
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  let w (_ : Cube ι) : ℝ := d⁻¹
  let b (y : Cube ι) (i : ι) := sign (y i)
  let t (i : ι) := if i ∈ s then r i else 0
  have hw : (∑ y, w y) = 1 := by simp [w, d, nsmul_eq_mul]
  have cover (x : Cube ι) : (∑ y, w y * CylinderCharge.density (b y) x) = 1 := by
    have bit (i : ι) : (∑ a : Bool, (1 + sign a * sign (x i))) = 2 := by
      cases h : x i <;> norm_num [sign, h]
    have expand :
        (∏ i, ∑ a : Bool, (1 + sign a * sign (x i))) =
        ∑ y : Cube ι, ∏ i, (1 + sign (y i) * sign (x i)) := by
      rw [Fintype.prod_sum]
    change (∑ y : Cube ι, d⁻¹ * ∏ i, (1 + sign (y i) * sign (x i))) = 1
    rw [← Finset.mul_sum, ← expand]
    simp only [bit, Finset.prod_const, Finset.card_univ]
    have hc : d = 2^Fintype.card ι := by simp [d, Cube, Fintype.card_pi]
    rw [← hc, inv_mul_cancel₀ hd]
  have budget : (∑ y, w y * (f y)^2) ≤ 1 := by
    have hh (y : Cube ι) : (f y)^2 = 1 := by
      rcases hf y with h | h <;> norm_num [h]
    simp only [hh, mul_one, hw, le_refl]
  have row (i : ι) : (∑ y, w y * (f y * b y i)) = fourierCoeff f {i} := by
    rw [coeff_in (inferInstance : Fintype (Cube ι)), average]
    simp [w, d, b, character, Finset.mul_sum]
  have energy (i : ι) : (∑ y, w y * b y i ^ 2) = 1 := by
    have hh (y : Cube ι) : b y i ^ 2 = 1 := by cases h : y i <;> norm_num [b, sign, h]
    simpa only [hh, mul_one] using hw
  have ht (i : ι) : fourierCoeff f {i} * t i = fourierCoeff f {i} * r i := by
    by_cases h : i ∈ s
    · simp [t, h]
    · simp [t, h, outside i h]
  have H := CylinderCharge.variance_charge w f b t 1 (by norm_num)
    (fun _ => by dsimp [w, d]; positivity) cover budget
  simp only [row, energy, one_mul, ht] at H
  refine H.trans_eq ?_
  calc
    (∑ i, t i ^ 2) = ∑ i ∈ s, t i ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      simp [t, hi]
    _ = _ := Finset.sum_congr rfl (fun i hi => by simp [t, hi])

theorem sqrt_of_common_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (s : Finset ι)
    (hs : fourierCoeff f s ≠ 0) (outside : ∀ i ∉ s, fourierCoeff f {i} = 0) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  have hc : s.card ≤ fourierDegree f := by
    unfold fourierDegree
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  have he : (singletonSum f)^2 ≤ (s.card : ℝ) := by
    simpa [singletonSum] using common_mask f hf s outside (fun _ => 1)
  calc
    singletonSum f ≤ |singletonSum f| := le_abs_self _
    _ = Real.sqrt ((singletonSum f)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (s.card : ℝ) := Real.sqrt_le_sqrt he
    _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast hc)

end StateTransfer
```
