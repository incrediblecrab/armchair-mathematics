```lean
open Set

namespace Shift13Bridge
noncomputable section

abbrev Site := Fin 4 → ℕ
abbrev Z3 := Fin 3 → ℤ
abbrev Z2 := Fin 2 → ℤ

def sorted4 (v : Site) : Site :=
  let p := min (v 0) (v 1)
  let q := max (v 0) (v 1)
  let r := min (v 2) (v 3)
  let s := max (v 2) (v 3)
  ![min p r, min (max p r) (min q s), max (max p r) (min q s), max q s]

set_option maxHeartbeats 4000000 in
private theorem sorted_le (v : Site) (i : Fin 4) (t : ℕ) :
    sorted4 v i ≤ t ↔ i.val < ∑ j : Fin 4, (if v j ≤ t then 1 else 0 : ℕ) := by
  let b : Fin 4 → ℕ := fun j => if v j ≤ t then 1 else 0
  have hs : ∑ j, b j = b 0 + (b 1 + (b 2 + b 3)) := by simp [Fin.sum_univ_succ]
  change sorted4 v i ≤ t ↔ i.val < ∑ j, b j
  rw [hs]
  clear hs
  by_cases h₀ : v 0 ≤ t <;> by_cases h₁ : v 1 ≤ t <;>
    by_cases h₂ : v 2 ≤ t <;> by_cases h₃ : v 3 ≤ t <;>
    fin_cases i <;>
    norm_num [b, sorted4, min_le_iff, max_le_iff, *]

theorem sorted_perm (v : Site) (π : Equiv.Perm (Fin 4)) : sorted4 (v ∘ π) = sorted4 v := by
  funext i
  have he (t : ℕ) : sorted4 (v ∘ π) i ≤ t ↔ sorted4 v i ≤ t := by
    rw [sorted_le, sorted_le]
    let F : Fin 4 → ℕ := fun j => if v j ≤ t then 1 else 0
    change (i.val < ∑ j, F (π j)) ↔ i.val < ∑ j, F j
    rw [Equiv.sum_comp π F]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem symmetric_lookup (F : ℕ → ℕ → ℕ → ℕ) (v : Site) (π : Equiv.Perm (Fin 4)) :
    let w := fun u : Site => F (sorted4 u 0) (sorted4 u 1) (sorted4 u 2)
    w (v ∘ π) = w v := by
  dsimp only
  rw [sorted_perm]

def coordinates (s : Z3) (p : Site) : Z3 :=
  s + ![(p 1 : ℤ) + p 2 + p 3, (p 2 : ℤ) + p 3, (p 3 : ℤ)]

def label (i : Fin 3) (d x : Z3) : Z2 :=
  fun j => x (i.succAbove j) - x i * d (i.succAbove j)

def baryDir (d : Z3) : Fin 4 → ℤ :=
  ![-d 0, d 0-d 1, d 1-d 2, d 2]

theorem label_diff (i : Fin 3) (d x y : Z3) (hp : d i = 1)
    (he : label i d x = label i d y) (j : Fin 3) :
    x j - y j = (x i - y i) * d j := by
  have h (k : Fin 2) := congrFun he k
  change ∀ k : Fin 2, x (i.succAbove k) - x i * d (i.succAbove k) =
    y (i.succAbove k) - y i * d (i.succAbove k) at h
  have hj : j = i ∨ ∃ k : Fin 2, i.succAbove k = j := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hj with rfl | ⟨k,rfl⟩
  · rw [hp, mul_one]
  · linear_combination h k

theorem label_fiber (s : Z3) (p q : Site) (i : Fin 3) (d : Z3) (hp : d i = 1)
    (ht : ∑ j, q j = ∑ j, p j)
    (he : label i d (coordinates s q) = label i d (coordinates s p)) :
    ∃ h : ℤ, ∀ j, (q j : ℤ) = (p j : ℤ) + h * baryDir d j := by
  let h := coordinates s q i - coordinates s p i
  have hc (j : Fin 3) : coordinates s q j - coordinates s p j = h * d j :=
    label_diff i d _ _ hp he j
  have h₀ := hc 0
  have h₁ := hc 1
  have h₂ := hc 2
  simp [coordinates] at h₀ h₁ h₂
  have ht' : (q 0 : ℤ) + q 1 + q 2 + q 3 = (p 0 : ℤ) + p 1 + p 2 + p 3 := by
    exact_mod_cast (show q 0 + q 1 + q 2 + q 3 = p 0 + p 1 + p 2 + p 3 by
      simpa [Fin.sum_univ_succ, Nat.add_assoc] using ht)
  refine ⟨h, fun j => ?_⟩
  fin_cases j <;> simp [baryDir] <;> nlinarith only [h₀,h₁,h₂,ht']

def gen : Fin 13 → Z3 :=
  ![![1,0,0], ![1,1,0], ![1,1,1], ![0,1,0], ![0,1,1], ![0,0,1],
    ![1,2,1], ![1,0,1], ![1,0,-1],
    ![3,2,1], ![1,-2,-1], ![1,2,-1], ![1,2,3]]

def orderMap : Fin 13 → Fin 4 → Fin 4 :=
  ![![2,3,1,0], ![1,3,2,0], ![1,2,3,0], ![0,3,2,1], ![0,2,3,1], ![0,1,3,2],
    ![2,3,0,1], ![1,3,0,2], ![1,2,0,3],
    ![0,1,2,3], ![1,0,2,3], ![2,0,1,3], ![3,0,1,2]]

def standardDir (k : Fin 13) : Fin 4 → ℤ :=
  if k.val < 6 then ![0,0,1,-1] else if k.val < 9 then ![1,1,-1,-1] else ![-3,1,1,1]

theorem identifies_axes (k : Fin 13) :
    ∃ π : Equiv.Perm (Fin 4), ∀ j,
      (if k.val < 10 then 1 else -1 : ℤ) * baryDir (gen k) (π j) = standardDir k j := by
  have hb : ∀ l : Fin 13, Function.Bijective (orderMap l) := by decide +kernel
  refine ⟨Equiv.ofBijective (orderMap k) (hb k), ?_⟩
  change ∀ j, (if k.val < 10 then 1 else -1 : ℤ) * baryDir (gen k) (orderMap k j) = standardDir k j
  fin_cases k <;> decide +kernel

def ascent (x y : ℝ) : ℕ := if x < y then 1 else 0
def level (x y z : ℝ) := 21 - ascent x y - ascent y z

theorem sample_inside (x y z : ℝ) (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) (hz : z ∈ Ico (0 : ℝ) 1)
    (a b c d : ℕ) (hn : a+b+c+d = level x y z) :
    let X := (b : ℝ)+c+d+ascent x y+ascent y z+x
    let Y := (c : ℝ)+d+ascent y z+y
    let Z := (d : ℝ)+z
    0 ≤ Z ∧ Z ≤ Y ∧ Y ≤ X ∧ X < 22 := by
  obtain ⟨hx₀,hx₁⟩ := hx
  obtain ⟨hy₀,hy₁⟩ := hy
  obtain ⟨hz₀,hz₁⟩ := hz
  have hall : a+b+c+d+ascent x y+ascent y z = 21 := by
    unfold level ascent at *
    split_ifs at * <;> omega
  have hall' : (a : ℝ)+b+c+d+ascent x y+ascent y z = 21 := by exact_mod_cast hall
  have step (u v : ℝ) (hu : 0 ≤ u) (hv : v < 1) : v ≤ (ascent u v : ℝ)+u := by
    by_cases h : u < v <;> simp [ascent,h] <;> linarith
  dsimp only
  obtain ⟨ha,hb,hc,hd⟩ : 0 ≤ (a : ℝ) ∧ 0 ≤ (b : ℝ) ∧ 0 ≤ (c : ℝ) ∧ 0 ≤ (d : ℝ) :=
    ⟨by positivity,by positivity,by positivity,by positivity⟩
  exact ⟨by linarith, by linarith [step y z hy₀ hz₁],
    by linarith [step x y hx₀ hy₁], by linarith⟩

end
end Shift13Bridge
```
