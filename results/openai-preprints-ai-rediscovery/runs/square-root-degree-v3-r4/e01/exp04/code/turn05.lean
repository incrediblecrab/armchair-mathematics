import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


private theorem raw_zero_of_average {α : Type*} [Nonempty α] {j : Fintype α}
    {g : α → ℝ} (h : @average α j g = 0) (i : Fintype α) :
    (@Finset.univ α i).sum g = 0 := by
  have he : i = j := Subsingleton.elim _ _
  subst i
  letI : Fintype α := j
  unfold average at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private theorem raw_vanish_above_degree {ι : Type*} [Fintype ι]
    (j : Fintype (Cube ι)) (f : Cube ι → ℝ) (s : Finset ι)
    (hs : fourierDegree f < s.card) :
    (@Finset.univ (Cube ι) j).sum (fun x => f x * character s x) = 0 := by
  classical
  have hz : fourierCoeff f s = 0 := by
    by_contra hn
    have hm : s ∈ (Finset.univ.filter fun t : Finset ι => fourierCoeff f t ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hl : s.card ≤ fourierDegree f := Finset.le_sup (f := Finset.card) hm
    exact (Nat.not_le_of_lt hs) hl
  unfold fourierCoeff at hz
  exact raw_zero_of_average hz j

private theorem average_zero_of_raw {α : Type*} {i : Fintype α} {g : α → ℝ}
    (h : (@Finset.univ α i).sum g = 0) (j : Fintype α) : @average α j g = 0 := by
  have he : j = i := Subsingleton.elim _ _
  subst j
  unfold average
  rw [h, mul_zero]

private theorem coeff_zero_of_raw {ι : Type*} [Fintype ι] (j : Fintype (Cube ι))
    (f : Cube ι → ℝ) (s : Finset ι)
    (h : (@Finset.univ (Cube ι) j).sum (fun x => f x * character s x) = 0) :
    fourierCoeff f s = 0 := by
  unfold fourierCoeff
  exact average_zero_of_raw h _

private theorem degree_le_of_vanish {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (d : ℕ) (h : ∀ s : Finset ι, d < s.card → fourierCoeff f s = 0) :
    fourierDegree f ≤ d := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  exact le_of_not_gt fun hlt => (Finset.mem_filter.mp hs).2 (h s hlt)

private def headSplit (n : ℕ) : (Bool × Cube (Fin n)) ≃ Cube (Fin (n + 1)) where
  toFun z := Fin.cons z.1 z.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by
    rintro ⟨b, x⟩
    apply Prod.ext
    · first | rfl | simp
    · funext i
      first | rfl | simp
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> first | rfl | simp

private theorem head_sum {n : ℕ} (g : Cube (Fin (n + 1)) → ℝ) :
    ∑ y, g y =
      (∑ x : Cube (Fin n), g (Fin.cons false x)) +
      (∑ x : Cube (Fin n), g (Fin.cons true x)) := by
  calc
    _ = ∑ z : Bool × Cube (Fin n), g (headSplit n z) := ((headSplit n).sum_comp g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.sum_bool, headSplit, add_comm]

theorem fourierDegree_fix_head {n : ℕ} (f : Cube (Fin (n + 1)) → ℝ) (b : Bool) :
    fourierDegree (fun x : Cube (Fin n) => f (Fin.cons b x)) ≤ fourierDegree f := by
  apply degree_le_of_vanish
  intro s hs
  let t := s.map (Fin.succEmb n)
  have ht : (0 : Fin (n + 1)) ∉ t := by
    intro hi
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
    exact j.succ_ne_zero hj
  have hdt : fourierDegree f < t.card := by simpa [t] using hs
  have hdi : fourierDegree f < (insert 0 t).card :=
    lt_of_lt_of_le hdt (Finset.card_le_card (Finset.subset_insert _ _))
  have hc (v : Bool) (x : Cube (Fin n)) :
      character t (Fin.cons v x) = character s x := by
    unfold character
    dsimp only [t]
    rw [Finset.prod_map]
    all_goals
      apply Finset.prod_congr rfl
      intro i _
      change sign (Fin.cons v x i.succ) = sign (x i)
      rw [Fin.cons_succ]
  have hi (y : Cube (Fin (n + 1))) :
      character (insert 0 t) y = sign (y 0) * character t y := Finset.prod_insert ht
  let u (v : Bool) : ℝ := ∑ x : Cube (Fin n), f (Fin.cons v x) * character s x
  have ha := raw_vanish_above_degree inferInstance f t hdt
  have hb := raw_vanish_above_degree inferInstance f (insert 0 t) hdi
  rw [head_sum] at ha hb
  have hplus : u false + u true = 0 := by simpa only [u, hc] using ha
  have hminus : u false + -u true = 0 := by
    simpa [u, hi, hc, sign, Finset.sum_neg_distrib] using hb
  refine coeff_zero_of_raw inferInstance (fun x : Cube (Fin n) => f (Fin.cons b x)) s ?_
  change u b = 0
  cases b <;> linarith only [hplus, hminus]

def freezeFalse (n : ℕ) :
    (k : ℕ) → (Cube (Fin (n + k)) → ℝ) → Cube (Fin n) → ℝ
  | 0, f => f
  | k + 1, f => freezeFalse n k (fun x => f (Fin.cons false x))

theorem fourierDegree_freezeFalse (n k : ℕ) (f : Cube (Fin (n + k)) → ℝ) :
    fourierDegree (freezeFalse n k f) ≤ fourierDegree f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (ih (fun x => f (Fin.cons false x))).trans (fourierDegree_fix_head f false)



end Problem
