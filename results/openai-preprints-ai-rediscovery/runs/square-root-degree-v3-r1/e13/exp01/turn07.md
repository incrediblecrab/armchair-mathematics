```lean
namespace StateTransfer

abbrev Transitions (σ : Type*) (n : ℕ) := Fin n → Bool → σ → σ

-- Index 0 is the last transition executed.
def run {σ : Type*} (start : σ) :
    (n : ℕ) → Transitions σ n → Cube (Fin n) → σ
  | 0, _, _ => start
  | n+1, L, x =>
      L 0 (x 0) (run start n (fun i => L i.succ) (fun i => x i.succ))

-- The adjoint of the sum/difference row update. No invertibility or
-- fixed-width assumption is needed; both branches may merge states.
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
    _ = _ := by simp [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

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

theorem coeff_transfer {σ : Type*} (start : σ) (n : ℕ) (L : Transitions σ n)
    (h : σ → ℤ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => (h (run start n L x) : ℝ)) s =
      ((2 : ℝ)^n)⁻¹ * (transfer start n L (fun i => decide (i ∈ s)) h : ℝ) := by
  classical
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by
    simp [Cube, Fintype.card_pi]
  rw [fourierCoeff, average, hc, transfer_eq, Int.cast_sum]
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

end StateTransfer
```
