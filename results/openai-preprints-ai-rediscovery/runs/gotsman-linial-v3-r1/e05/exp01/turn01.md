```lean
def scShift {n : ℕ} (a x : Cube n) : Cube n :=
  fun j => Bool.xor (a j) (x j)

def scPerm {n : ℕ} (x : Cube n) : Cube n ≃ Cube n where
  toFun a := scShift a x
  invFun a := scShift a x
  left_inv := by
    intro a
    funext j
    cases ha : a j <;> cases hx : x j <;> simp [scShift, ha, hx]
  right_inv := by
    intro a
    funext j
    cases ha : a j <;> cases hx : x j <;> simp [scShift, ha, hx]

theorem scShift_flip {n : ℕ} (a x : Cube n) (i : Fin n) :
    scShift a (flipAt i x) = flipAt i (scShift a x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [scShift, flipAt, Function.update_self]
    cases a i <;> cases x i <;> rfl
  · simp [scShift, flipAt, h]

noncomputable def scMean {n : ℕ} (F : Cube n → ℝ) : ℝ :=
  (∑ a, F a) / (2 : ℝ)^n

theorem scMean_shift {n : ℕ} (x : Cube n) (F : Cube n → ℝ) :
    scMean (fun a => F (scShift a x)) = scMean F := by
  exact congrArg (fun s : ℝ => s / (2 : ℝ)^n) ((scPerm x).sum_comp F)

def scRead (s : Bool) : Option Bool → Bool → Bool
  | none, u => u
  | some b, _ => Bool.xor s b

def scDist (a b : Bool) : ℝ := if a = b then 0 else 1

def scFlux : Option Bool → Option Bool → ℝ
  | none, none => 0
  | some a, some b => scDist a b
  | _, _ => 1 / 2

def scVacant : Option Bool → Option Bool → ℝ
  | none, none => 1
  | _, _ => 0

theorem scLocal (a b : Option Bool) (u v : Bool) :
    (scDist (scRead false a u) (scRead false b v) +
      scDist (scRead true a u) (scRead true b v)) / 2 =
      scFlux a b + scVacant a b * scDist u v := by
  cases a with
  | none =>
    cases b with
    | none => cases u <;> cases v <;> norm_num [scRead, scDist, scFlux, scVacant]
    | some b =>
      cases b <;> cases u <;> cases v <;> norm_num [scRead, scDist, scFlux, scVacant]
  | some a =>
    cases b with
    | none =>
      cases a <;> cases u <;> cases v <;> norm_num [scRead, scDist, scFlux, scVacant]
    | some b =>
      cases a <;> cases b <;> norm_num [scRead, scDist, scFlux, scVacant, Bool.xor]

def scJoin {n : ℕ} (g : Cube n → Option Bool) (f : Cube n → Bool)
    (a : Cube n) (s : Bool) (x : Cube n) : Bool :=
  scRead s (g (scShift a x)) (f x)

theorem scFixedEdge {n : ℕ} (g : Cube n → Option Bool) (f : Cube n → Bool)
    (x : Cube n) (i : Fin n) :
    scMean (fun a =>
      (scDist (scJoin g f a false x) (scJoin g f a false (flipAt i x)) +
       scDist (scJoin g f a true x) (scJoin g f a true (flipAt i x))) / 2) =
    scMean (fun z => scFlux (g z) (g (flipAt i z))) +
    scMean (fun z => scVacant (g z) (g (flipAt i z))) * scDist (f x) (f (flipAt i x)) := by
  let D := scDist (f x) (f (flipAt i x))
  let H := fun z : Cube n => scFlux (g z) (g (flipAt i z)) +
    scVacant (g z) (g (flipAt i z)) * D
  calc
    _ = scMean (fun a => H (scShift a x)) := by
      apply congrArg (fun F : Cube n → ℝ => scMean F)
      funext a
      unfold scJoin
      rw [scShift_flip]
      exact scLocal _ _ _ _
    _ = scMean H := scMean_shift x H
    _ = _ := by
      simp only [scMean, H, D, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
```
