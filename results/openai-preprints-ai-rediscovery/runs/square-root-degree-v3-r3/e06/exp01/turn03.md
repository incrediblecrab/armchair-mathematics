```lean
noncomputable section
open Classical

theorem ac_avg_sum {α J : Type*} [Fintype α] [Fintype J] (g : J → α → ℝ) :
    average (fun x => ∑ j, g j x) = ∑ j, average (g j) := by
  unfold average
  rw [← Finset.mul_sum, Finset.sum_comm]

theorem ac_avg_scale {α : Type*} [Fintype α] (a : ℝ) (g : α → ℝ) :
    average (fun x => a * g x) = a * average g := by
  unfold average
  rw [← Finset.mul_sum]
  ring

theorem ac_avg_add {α : Type*} [Fintype α] (g k : α → ℝ) :
    average (fun x => g x + k x) = average g + average k := by
  simp [average, Finset.sum_add_distrib, mul_add]

theorem ac_avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [average, nsmul_eq_mul, ← mul_assoc, hn]

theorem ac_ch_mem {ι : Type*} (s : Finset ι) (i : ι) (hi : i ∈ s)
    (x : Cube ι) (b : Bool) :
    character s (Function.update x i b) = sign b * character (s.erase i) x := by
  conv_lhs => rw [← Finset.insert_erase hi]
  simp only [character, Finset.prod_insert (Finset.notMem_erase i s), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem ac_ch_notMem {ι : Type*} (s : Finset ι) (i : ι) (hi : i ∉ s)
    (x : Cube ι) (b : Bool) : character s (Function.update x i b) = character s x := by
  unfold character
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]

theorem ac_ch_cancel {ι : Type*} [Fintype ι] (s t : Finset ι) (i : ι)
    (hs : i ∈ s) (ht : i ∉ t) :
    average (fun x => character s x * character t x) = 0 := by
  let g (x : Cube ι) := character s x * character t x
  have h := ct_average_split g i
  have e : ctChild g i true = fun x => -(ctChild g i false x) := by
    funext x
    simp [ctChild, g, ac_ch_mem s i hs, ac_ch_notMem t i ht, sign]
  have en : average (fun x => -(ctChild g i false x)) = -average (ctChild g i false) := by
    simp [average, Finset.sum_neg_distrib]
  rw [e, en] at h
  change average g = 0
  linarith

theorem ac_ortho {ι : Type*} [Fintype ι] (s t : Finset ι) :
    average (fun x => character s x * character t x) = if s = t then 1 else 0 := by
  by_cases he : s = t
  · subst t
    have hh (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
    simp [character, ← Finset.prod_mul_distrib, hh, ac_avg_const]
  · rw [if_neg he]
    by_cases hst : s ⊆ t
    · have hts : ¬ t ⊆ s := fun h => he (le_antisymm hst h)
      obtain ⟨i, hit, his⟩ := Finset.not_subset.mp hts
      simpa only [mul_comm] using ac_ch_cancel t s i hit his
    · obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hst
      exact ac_ch_cancel s t i his hit

theorem ac_energy {ι J : Type*} [Fintype ι] [Fintype J] (b : J → Finset ι)
    (hb : Function.Injective b) (a : J → ℝ) :
    average (fun x => (∑ i, a i * character (b i) x)^2) = ∑ i, (a i)^2 := by
  have ex (x : Cube ι) : (∑ i, a i * character (b i) x)^2 =
      ∑ i, ∑ j, (a i * a j) * (character (b i) x * character (b j) x) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [ex, ac_avg_sum, ac_avg_scale, ac_ortho, hb.eq_iff]
  simp [mul_ite, pow_two]

def acZ {ι : Type*} [Fintype ι] (x : Cube ι) : ℝ := ∑ i, sign (x i)

theorem ac_uniform_energy {ι : Type*} [Fintype ι] :
    average (fun x : Cube ι => (acZ x)^2) = (Fintype.card ι : ℝ) := by
  simpa [acZ, character] using ac_energy (fun i : ι => ({i} : Finset ι))
    (by intro i j h; simpa using h) (fun _ => 1)

theorem ac_cover_bound {ι J : Type*} [Fintype ι] [Fintype J]
    {K : J → Type*} [∀ j, Fintype (K j)] (point : ∀ j, K j → Cube ι)
    (p cost : J → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (hmix : ∀ g : Cube ι → ℝ, average g =
      ∑ j, p j * average (fun y => g (point j y)))
    (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hmono : ∀ j, ∃ v : ℝ, ∀ y, f (point j y) = v)
    (hlocal : ∀ j (r : ℝ), (Fintype.card ι : ℝ) - cost j ≤
      average (fun y => (acZ (point j y) - r)^2)) :
    (singletonSum f)^2 ≤ ∑ j, p j * cost j := by
  let L := singletonSum f
  have hc : average (fun x => f x * acZ x) = L := by
    simp [L, acZ, Finset.mul_sum, ac_avg_sum, singletonSum, fourierCoeff, character]
  have ex (x : Cube ι) : (acZ x - L * f x)^2 =
      (acZ x)^2 + (-(2*L)) * (f x * acZ x) + L^2 := by
    rcases hf x with h | h <;> rw [h] <;> ring
  have he : average (fun x => (acZ x - L * f x)^2) = (Fintype.card ι : ℝ) - L^2 := by
    simp only [ex, ac_avg_add, ac_avg_scale, ac_avg_const, hc, ac_uniform_energy]
    ring
  have hh : ∑ j, p j * ((Fintype.card ι : ℝ) - cost j) ≤
      ∑ j, p j * average (fun y => (acZ (point j y) - L * f (point j y))^2) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
    obtain ⟨v, hv⟩ := hmono j
    simpa only [hv] using hlocal j (L*v)
  rw [← hmix (fun x => (acZ x - L * f x)^2), he] at hh
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at hh
  change L^2 ≤ _
  linarith

end
```
