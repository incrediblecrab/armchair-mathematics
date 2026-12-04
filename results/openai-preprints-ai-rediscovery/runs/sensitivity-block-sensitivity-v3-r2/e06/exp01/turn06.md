```lean
namespace FCMin

noncomputable section

variable {I : Type}

def delta (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f (flip x B) != f x

def Degree : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | k + 1, f => ∀ B : Finset I, Degree k (delta B f)

theorem degree_false (k : ℕ) : Degree (I := I) k (fun _ => false) := by
  induction k with
  | zero => intro x y; rfl
  | succ k ih => intro B; exact ih

theorem degree_xor (k : ℕ) (f g : (I → Bool) → Bool)
    (hf : Degree k f) (hg : Degree k g) : Degree k (fun x => f x != g x) := by
  induction k generalizing f g with
  | zero =>
    intro x y
    rw [hf x y, hg x y]
  | succ k ih =>
    intro B
    have he : delta B (fun x => f x != g x) = fun x => delta B f x != delta B g x := by
      funext x
      unfold delta
      cases f (flip x B) <;> cases f x <;> cases g (flip x B) <;> cases g x <;> rfl
    rw [he]
    exact ih _ _ (hf B) (hg B)

def par {J : Type} (U : Finset J) (a : J → (I → Bool) → Bool) (x : I → Bool) : Bool :=
  decide ((∑ j ∈ U, (a j x).toNat) % 2 = 1)

theorem degree_par {J : Type} (k : ℕ) (a : J → (I → Bool) → Bool)
    (ha : ∀ j, Degree k (a j)) (U : Finset J) : Degree k (par U a) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have he : par ∅ a = fun _ => false := by funext x; simp [par]
    rw [he]
    exact degree_false k
  | @insert j U hj ih =>
    have he : par (insert j U) a = fun x => a j x != par U a x := by
      funext x
      simp only [par, Finset.sum_insert hj]
      cases h : a j x <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add]
      · cases h' : decide ((∑ t ∈ U, (a t x).toNat) % 2 = 1) <;> rfl
      · by_cases hr : (∑ t ∈ U, (a t x).toNat) % 2 = 1
        · have hs : (1 + ∑ t ∈ U, (a t x).toNat) % 2 ≠ 1 := by omega
          simp [hr, hs]
        · have hs : (1 + ∑ t ∈ U, (a t x).toNat) % 2 = 1 := by omega
          simp [hr, hs]
    rw [he]
    exact degree_xor k _ _ (ha j) ih

variable [Fintype I]

def supp (f : (I → Bool) → Bool) : Finset (I → Bool) :=
  Finset.univ.filter fun x => f x = true

theorem sum_bool {J : Type} [Fintype J] (a : J → Bool) :
    (∑ j, (a j).toNat) = (Finset.univ.filter fun j => a j = true).card := by
  classical
  have he (j : J) : (a j).toNat = if a j = true then 1 else 0 := by
    cases a j <;> rfl
  simp [he, Finset.sum_boole]

theorem sum_delta (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i : I, (delta {i} f x).toNat) = sensitivityAt f x := by
  classical
  rw [sum_bool]
  unfold sensitivityAt
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold delta
  cases f (flip x {i}) <;> cases f x <;> decide

theorem odd_degree (f : (I → Bool) → Bool) (hf : Degree 4 f) :
    Degree 3 (fun x => decide (sensitivityAt f x % 2 = 1)) := by
  have he : (fun x => decide (sensitivityAt f x % 2 = 1)) =
      par Finset.univ (fun i : I => delta {i} f) := by
    funext x
    simp [par, sum_delta]
  rw [he]
  exact degree_par _ _ (fun j => hf {j}) _

theorem odd_weight (f : (I → Bool) → Bool) :
    (supp (fun x => decide (sensitivityAt f x % 2 = 1))).card =
      ∑ x, sensitivityAt f x % 2 := by
  classical
  rw [← sum_bool]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : sensitivityAt f x % 2 = 1
  · simp [h]
  · have hh : sensitivityAt f x % 2 = 0 := by omega
    simp [hh]

end
end FCMin
```
