```lean
noncomputable section
open Classical

namespace AffineBudget

private theorem avg_sum {α J : Type*} [Fintype α] [Fintype J] (g : J → α → ℝ) :
    average (fun x => ∑ j, g j x) = ∑ j, average (g j) := by
  unfold average
  rw [← Finset.mul_sum, Finset.sum_comm]

private theorem avg_scale {α : Type*} [Fintype α] (a : ℝ) (g : α → ℝ) :
    average (fun x => a * g x) = a * average g := by
  unfold average
  rw [← Finset.mul_sum]
  ring

private theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [average, nsmul_eq_mul, ← mul_assoc, hn]

private theorem avg_add {α : Type*} [Fintype α] (g k : α → ℝ) :
    average (fun x => g x + k x) = average g + average k := by
  simp [average, Finset.sum_add_distrib, mul_add]

private theorem ch_mem {ι : Type*} (s : Finset ι) (i : ι) (hi : i ∈ s)
    (x : Cube ι) (b : Bool) :
    character s (Function.update x i b) = sign b * character (s.erase i) x := by
  conv_lhs => rw [← Finset.insert_erase hi]
  simp only [character, Finset.prod_insert (Finset.notMem_erase i s), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem ch_notMem {ι : Type*} (s : Finset ι) (i : ι) (hi : i ∉ s)
    (x : Cube ι) (b : Bool) : character s (Function.update x i b) = character s x := by
  unfold character
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]

private theorem cancel {ι : Type*} [Fintype ι] (s t : Finset ι) (i : ι)
    (hs : i ∈ s) (ht : i ∉ t) :
    average (fun x => character s x * character t x) = 0 := by
  let g (x : Cube ι) := character s x * character t x
  have h := ct_average_split g i
  have e : ctChild g i true = fun x => -(ctChild g i false x) := by
    funext x
    simp [ctChild, g, ch_mem s i hs, ch_notMem t i ht, sign]
  have en : average (fun x => -(ctChild g i false x)) = -average (ctChild g i false) := by
    simp [average, Finset.sum_neg_distrib]
  rw [e, en] at h
  change average g = 0
  linarith

private theorem ortho {ι : Type*} [Fintype ι] (s t : Finset ι) :
    average (fun x => character s x * character t x) = if s = t then 1 else 0 := by
  by_cases he : s = t
  · subst t
    have hh (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
    simp [character, ← Finset.prod_mul_distrib, hh, avg_const]
  · rw [if_neg he]
    by_cases hst : s ⊆ t
    · have hts : ¬ t ⊆ s := fun h => he (le_antisymm hst h)
      obtain ⟨i, hit, his⟩ := Finset.not_subset.mp hts
      simpa only [mul_comm] using cancel t s i hit his
    · obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hst
      exact cancel s t i his hit

private theorem energy {ι J : Type*} [Fintype ι] [Fintype J] (b : J → Finset ι)
    (hb : Function.Injective b) (a : J → ℝ) :
    average (fun x => (∑ i, a i * character (b i) x)^2) = ∑ i, (a i)^2 := by
  have ex (x : Cube ι) : (∑ i, a i * character (b i) x)^2 =
      ∑ i, ∑ j, (a i * a j) * (character (b i) x * character (b j) x) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [ex, avg_sum, avg_scale, ortho, hb.eq_iff]
  simp [mul_ite, pow_two]

def score {ι : Type*} [Fintype ι] (x : Cube ι) : ℝ := ∑ i, sign (x i)

private theorem score_energy {ι : Type*} [Fintype ι] :
    average (fun x : Cube ι => (score x)^2) = (Fintype.card ι : ℝ) := by
  simpa [score, character] using energy (fun i : ι => ({i} : Finset ι))
    (by intro i j h; simpa using h) (fun _ => 1)

def fiber {ι κ : Type*} [Fintype ι] (s : ι → Finset κ) (u : Finset κ) : Finset ι :=
  Finset.univ.filter (fun i => s i = u)

def cost {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ι → Finset κ) : ℝ :=
  (Fintype.card ι : ℝ) -
    ∑ u : Finset κ, if u = ∅ then 0 else (((fiber s u).card % 2 : ℕ) : ℝ)

private theorem signs_sq {ι : Type*} (S : Finset ι) (b : ι → Bool) :
    ((S.card % 2 : ℕ) : ℝ) ≤ (∑ i ∈ S, sign (b i))^2 := by
  let D := S.filter (fun i => b i = true)
  have hc : (∑ i ∈ S, if b i = true then (1:ℝ) else 0) = (D.card : ℝ) := by
    calc
      _ = ∑ i ∈ D, (1 : ℝ) := by simp only [D, Finset.sum_filter]
      _ = _ := by simp
  have hi (i : ι) : sign (b i) = 1 - 2 * (if b i = true then (1:ℝ) else 0) := by
    cases h : b i <;> norm_num [sign, h]
  have he : (∑ i ∈ S, sign (b i)) = (S.card : ℝ) - 2 * (D.card : ℝ) := by
    simp_rw [hi]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
    simp
  by_cases hz : S.card % 2 = 0
  · rw [hz, Nat.cast_zero]
    exact sq_nonneg _
  · have hm := Nat.mod_lt S.card (by decide : 0 < 2)
    have ho : S.card % 2 = 1 := by omega
    rw [ho, Nat.cast_one, he]
    have hn : S.card + 1 ≤ 2 * D.card ∨ 2 * D.card + 1 ≤ S.card := by omega
    rcases hn with h | h
    · have h' : (S.card : ℝ) + 1 ≤ 2 * (D.card : ℝ) := by exact_mod_cast h
      have hh : (1:ℝ) ≤ 2 * (D.card : ℝ) - S.card := by linarith
      nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hh]
    · have h' : 2 * (D.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast h
      have hh : (1:ℝ) ≤ (S.card : ℝ) - 2 * D.card := by linarith
      nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hh]

theorem local_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (point : Cube κ → Cube ι) (s : ι → Finset κ) (b : ι → Bool)
    (ha : ∀ y i, sign (point y i) = sign (b i) * character (s i) y) (r : ℝ) :
    (Fintype.card ι : ℝ) - cost s ≤ average (fun y => (score (point y) - r)^2) := by
  let B (u : Finset κ) : ℝ := ∑ i ∈ fiber s u, sign (b i)
  let a (u : Finset κ) : ℝ := B u - (if u = ∅ then r else 0)
  have hb (y : Cube κ) : (∑ u, B u * character u y) = score (point y) := by
    calc
      _ = ∑ u : Finset κ, ∑ i : ι,
          if s i = u then sign (b i) * character u y else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [B, fiber, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        unfold score
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ha]
        simp
  have ex (y : Cube κ) : score (point y) - r = ∑ u, a u * character u y := by
    calc
      _ = (∑ u, B u * character u y) - r := by rw [hb]
      _ = _ := by simp [a, sub_mul, ite_mul, Finset.sum_sub_distrib, character]
  have lb (u : Finset κ) :
      (if u = ∅ then 0 else (((fiber s u).card % 2 : ℕ) : ℝ)) ≤ (a u)^2 := by
    by_cases h : u = ∅
    · rw [if_pos h]
      exact sq_nonneg _
    · simpa only [a, B, if_neg h, sub_zero] using signs_sq (fiber s u) b
  calc
    _ = ∑ u : Finset κ, if u = ∅ then 0 else (((fiber s u).card % 2 : ℕ) : ℝ) := by
      unfold cost
      ring
    _ ≤ ∑ u, (a u)^2 := Finset.sum_le_sum fun u _ => lb u
    _ = _ := by
      simp only [ex]
      exact (energy (fun u : Finset κ => u) (fun _ _ h => h) a).symm

theorem affine_cover_bound {ι J : Type*} [Fintype ι] [Fintype J]
    {κ : J → Type*} [∀ j, Fintype (κ j)]
    (point : ∀ j, Cube (κ j) → Cube ι) (s : ∀ j, ι → Finset (κ j)) (b : J → ι → Bool)
    (ha : ∀ j y i, sign (point j y i) = sign (b j i) * character (s j i) y)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (hmix : ∀ g : Cube ι → ℝ, average g = ∑ j, p j * average (fun y => g (point j y)))
    (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hmono : ∀ j, ∃ v : ℝ, ∀ y, f (point j y) = v) :
    (singletonSum f)^2 ≤ ∑ j, p j * cost (s j) := by
  let L := singletonSum f
  have hc : average (fun x => f x * score x) = L := by
    simp [L, score, Finset.mul_sum, avg_sum, singletonSum, fourierCoeff, character]
  have ex (x : Cube ι) : (score x - L * f x)^2 =
      (score x)^2 + (-(2*L)) * (f x * score x) + L^2 := by
    rcases hf x with h | h <;> rw [h] <;> ring
  have he : average (fun x => (score x - L * f x)^2) = (Fintype.card ι : ℝ) - L^2 := by
    simp only [ex, avg_add, avg_scale, avg_const, hc, score_energy]
    ring
  have hh : ∑ j, p j * ((Fintype.card ι : ℝ) - cost (s j)) ≤
      ∑ j, p j * average (fun y => (score (point j y) - L * f (point j y))^2) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
    obtain ⟨v, hv⟩ := hmono j
    simpa only [hv] using local_bound (point j) (s j) (b j) (ha j) (L*v)
  rw [← hmix (fun x => (score x - L * f x)^2), he] at hh
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at hh
  change L^2 ≤ _
  linarith

end AffineBudget
end
```
