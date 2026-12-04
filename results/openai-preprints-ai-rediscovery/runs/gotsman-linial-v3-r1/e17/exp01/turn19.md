```lean
-- Two pivot bits with equal signed first moments have weights (u,v,v,w)
-- in the order (++,+-,-+,--). This includes moving decoded pairs: the
-- pair may be diagonal on some doubletons and antidiagonal on others.
noncomputable def dqCard (u v w : ℝ) : ℕ :=
  (if u = 0 then 0 else 1) + 2 * (if v = 0 then 0 else 1) +
    (if w = 0 then 0 else 1)

private theorem dqLocal (u v w : ℝ) (hn : u+2*v+w = 1) :
    1 ≤ dqCard u v w ∧
    (v*(u-w) ≠ 0 → 3 ≤ dqCard u v w) ∧
    (v*(u-w) = 0 →
      (v*(u+w) ≠ 0 → 4 ≤ dqCard u v w) ∧
      (v*(u+w) = 0 → dqCard u v w ≤ 2)) := by
  constructor
  · by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> by_cases hw : w = 0 <;>
      norm_num [dqCard, hu, hv, hw] at hn ⊢
  constructor
  · intro h
    have hv : v ≠ 0 := fun he => h (by simp [he])
    by_cases hu : u = 0
    · have hw : w ≠ 0 := fun he => h (by simp [hu, he])
      norm_num [dqCard, hu, hv, hw]
    · by_cases hw : w = 0 <;> norm_num [dqCard, hu, hv, hw]
  · intro hz
    by_cases hv : v = 0
    · by_cases hu : u = 0 <;> by_cases hw : w = 0 <;>
        norm_num [dqCard, hu, hv, hw]
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hv)
    subst w
    by_cases hu : u = 0
    · norm_num [dqCard, hu, hv]
    · have hh : u+u ≠ 0 := fun h => hu (by linarith only [h])
      norm_num [dqCard, hu, hv, mul_ne_zero hv hh]

noncomputable def dqSupport {Y : Type*} [Fintype Y] (F : Y → ℝ) : ℝ :=
  ∑ y, if F y = 0 then 0 else (1 : ℝ)

private theorem dqCharge {Y : Type*} [Fintype Y] (s : Y → ℕ) (F : Y → ℝ)
    (c : ℕ) (hmin : ∀ y, 1 ≤ s y) (hbal : ∑ y, ((s y : ℝ)-2) = 0)
    (hh : ∀ y, F y ≠ 0 → 2+c ≤ s y) :
    (c : ℝ)*dqSupport F ≤ ∑ y, if s y = 1 then (1 : ℝ) else 0 := by
  classical
  calc
    _ = ∑ y, (c : ℝ) * (if F y = 0 then 0 else (1 : ℝ)) := by
      rw [dqSupport, Finset.mul_sum]
    _ ≤ ∑ y, (((s y : ℝ)-2) + (if s y = 1 then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hf : F y = 0
      · by_cases hs : s y = 1
        · norm_num [hs,hf]
        · have hb : (2 : ℝ) ≤ s y := by
            exact_mod_cast (show 2 ≤ s y by have := hmin y; omega)
          simp only [if_pos hf, mul_zero, if_neg hs, add_zero]
          exact sub_nonneg.mpr hb
      · have hb : (2 : ℝ)+(c : ℝ) ≤ (s y : ℝ) := by exact_mod_cast hh y hf
        rw [if_neg hf, mul_one]
        split <;> linarith only [hb]
    _ = _ := by rw [Finset.sum_add_distrib, hbal, zero_add]

-- The first test v*(u-w) has degree ≤3: u-w is the common affine
-- first moment. After it vanishes, every hit of the degree-four test
-- v*(u+w) costs TWO excess hits, compensating for its weaker floor.
theorem dqOneEighth {Y : Type*} [Fintype Y] (u v w : Y → ℝ) (s : Y → ℕ)
    (hs : ∀ y, s y = dqCard (u y) (v y) (w y))
    (hn : ∀ y, u y + 2*v y + w y = 1)
    (hbal : ∑ y, ((s y : ℝ)-2) = 0)
    (floor₃ : (∃ y, v y*(u y-w y) ≠ 0) →
      (Fintype.card Y : ℝ) ≤ 8*dqSupport (fun y => v y*(u y-w y)))
    (floor₄ : (∃ y, v y*(u y+w y) ≠ 0) →
      (Fintype.card Y : ℝ) ≤ 16*dqSupport (fun y => v y*(u y+w y)))
    (hδ : 8*(∑ y, if s y = 1 then (1 : ℝ) else 0) < (Fintype.card Y : ℝ)) :
    ∀ y, s y = 2 := by
  classical
  have loc (y : Y) := dqLocal (u y) (v y) (w y) (hn y)
  simp_rw [← hs] at loc
  have J (y : Y) : v y*(u y-w y) = 0 := by
    by_contra hy
    have h := dqCharge s (fun z => v z*(u z-w z)) 1
      (fun z => (loc z).1) hbal (fun z => (loc z).2.1)
    simp only [Nat.cast_one, one_mul] at h
    linarith only [floor₃ ⟨y,hy⟩, h, hδ]
  have H (y : Y) : v y*(u y+w y) = 0 := by
    by_contra hy
    have h := dqCharge s (fun z => v z*(u z+w z)) 2
      (fun z => (loc z).1) hbal (fun z => ((loc z).2.2 (J z)).1)
    norm_num only [Nat.cast_ofNat] at h
    linarith only [floor₄ ⟨y,hy⟩, h, hδ]
  have hpos (y : Y) : 0 ≤ (2 : ℝ)-(s y : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast ((loc y).2.2 (J y)).2 (H y))
  have hz : (∑ y, ((2 : ℝ)-(s y : ℝ))) = 0 := by
    calc
      _ = ∑ y, -((s y : ℝ)-2) :=
        Finset.sum_congr rfl fun y _ => (neg_sub (s y : ℝ) 2).symm
      _ = 0 := by rw [Finset.sum_neg_distrib,hbal,neg_zero]
  intro y
  have h := Finset.single_le_sum (s := Finset.univ)
    (fun z (_ : z ∈ (Finset.univ : Finset Y)) => hpos z) (Finset.mem_univ y)
  rw [hz] at h
  exact_mod_cast (show (s y : ℝ) = 2 by linarith only [h,hpos y])

-- Sharpness, with three low-slope residual bits a,b,h ∈ {0,1}.
-- The actual quadratic score on pivot signs x,z is x*z+(x+z)*A+M.
-- Multiplying it by x*z gives the four entries below (weights scaled by 4).
def dqExample (y : Fin 8) : ℤ × ℤ × ℤ :=
  let a : ℤ := (y.val % 2 : ℕ)
  let b : ℤ := (y.val / 2 % 2 : ℕ)
  let h : ℤ := (y.val / 4 : ℕ)
  let A := 1-a-b+3*h
  let M := 1-2*(1-h)*(a+b)
  (1+2*A+M, 1-M, 1-2*A+M)

def dqExampleSize (y : Fin 8) : ℕ :=
  let t := dqExample y
  (if t.1 = 0 then 0 else 1) + 2*(if t.2.1 = 0 then 0 else 1) +
    (if t.2.2 = 0 then 0 else 1)

theorem dqSharp :
    (∀ y : Fin 8, dqExampleSize y = (![1,2,2,3,2,2,2,2] : Fin 8 → ℕ) y) ∧
    (∑ y, dqExampleSize y) = 16 ∧
    (Finset.univ.filter (fun y : Fin 8 => dqExampleSize y = 1)).card = 1 := by
  decide
```
