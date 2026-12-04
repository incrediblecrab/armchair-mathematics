```lean
namespace FoldInc

def flip {ι : Type*} : Cube ι ≃ Cube ι where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem even_vanish {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hf : ∀ x, f (fun i => !(x i)) = -f x) (s : Finset ι) (he : Even s.card) :
    fourierCoeff f s = 0 := by
  classical
  have hn (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  have hx (x : Cube ι) : character s (flip x) = character s x := by
    change (∏ i ∈ s, sign (!(x i))) = ∏ i ∈ s, sign (x i)
    simp_rw [hn]
    rw [Finset.prod_neg, he.neg_one_pow, one_mul]
  have hy (x : Cube ι) : f (flip x) = -f x := hf x
  have hh := (flip (ι := ι)).sum_comp (fun x => f x * character s x)
  simp only [hy, hx, neg_mul, Finset.sum_neg_distrib] at hh
  have hz : ∑ x, f x * character s x = 0 := by linarith
  unfold fourierCoeff average
  rw [hz, mul_zero]

theorem quintic_support {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (ha : ∀ x, f (fun i => !(x i)) = -f x) (hd : fourierDegree f ≤ 5)
    (g : Finset ι → ℤ) (hg : ∀ s, (g s : ℝ) = 16 * fourierCoeff f s)
    (z : Finset ι) (h1 : z.card ≠ 1) (h3 : z.card ≠ 3) (h5 : z.card ≠ 5) : g z = 0 := by
  classical
  have hv : fourierCoeff f z = 0 := by
    by_cases hbig : 5 < z.card
    · by_contra hn
      have hm : z ∈ (Finset.univ.filter fun t : Finset ι => fourierCoeff f t ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      have hh : z.card ≤ fourierDegree f := Finset.le_sup (f := Finset.card) hm
      omega
    · apply even_vanish f ha
      obtain h | h | h : z.card = 0 ∨ z.card = 2 ∨ z.card = 4 := by omega
      all_goals rw [h]; decide
  have hz : (g z : ℝ) = 0 := by rw [hg, hv, mul_zero]
  exact_mod_cast hz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cone (g : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  ∑ z : Finset ι with s ⊆ z, g z

def mass (g : Finset ι → ℤ) (s : Finset ι) (k : ℕ) : ℤ :=
  ∑ z : Finset ι with s ⊆ z ∧ z.card = k, g z

def supported (g : Finset ι → ℤ) : Prop :=
  ∀ z, z.card ≠ 1 → z.card ≠ 3 → z.card ≠ 5 → g z = 0

theorem levels (g : Finset ι → ℤ) (hg : supported g) (s : Finset ι) :
    cone g s = mass g s 1 + mass g s 3 + mass g s 5 := by
  simp only [cone, mass, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h1 : z.card = 1
  · simp [h1]
  by_cases h3 : z.card = 3
  · simp [h3]
  by_cases h5 : z.card = 5
  · simp [h5]
  simp [hg z h1 h3 h5]

theorem mass_step (g : Finset ι → ℤ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ Finset.univ \ s, mass g (insert i s) k =
      ((k-s.card : ℕ) : ℤ) * mass g s k := by
  simp only [mass, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : s ⊆ z ∧ z.card = k
  · obtain ⟨hs, rfl⟩ := h
    simp only [Finset.insert_subset_iff, hs, and_true, ite_true]
    rw [Finset.sum_ite_mem]
    have he : (Finset.univ \ s) ∩ z = z \ s := by ext i; simp [and_comm]
    simp [he, Finset.card_sdiff_of_subset hs, nsmul_eq_mul]
  · have hh (i : ι) : ¬(insert i s ⊆ z ∧ z.card = k) :=
      fun hi => h ⟨(Finset.insert_subset_iff.mp hi.1).2, hi.2⟩
    simp [h, hh]

theorem above_step (g : Finset ι → ℤ) (hg : supported g) (s : Finset ι) :
    ∑ i ∈ Finset.univ \ s, cone g (insert i s) =
      ((1-s.card : ℕ) : ℤ)*mass g s 1 +
      ((3-s.card : ℕ) : ℤ)*mass g s 3 +
      ((5-s.card : ℕ) : ℤ)*mass g s 5 := by
  simp_rw [levels g hg, Finset.sum_add_distrib, mass_step]

theorem mass_too_small (g : Finset ι → ℤ) (s : Finset ι) (k : ℕ) (h : k < s.card) :
    mass g s k = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hs, hk⟩ := (Finset.mem_filter.mp hz).2
  have := Finset.card_le_card hs
  omega

def divisible (g : Finset ι → ℤ) : Prop :=
  ∀ s : Finset ι, s.Nonempty → s.card ≤ 5 → (2 : ℤ)^(5-s.card) ∣ cone g s

theorem incident_dvd (g : Finset ι → ℤ) (hd : divisible g) (s : Finset ι) (hs : s.card < 5) :
    (2 : ℤ)^(4-s.card) ∣ ∑ i ∈ Finset.univ \ s, cone g (insert i s) := by
  apply Finset.dvd_sum
  intro i hi
  have hc := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2
  have hh := hd (insert i s) (Finset.insert_nonempty _ _) (by omega)
  rwa [show 5 - (insert i s).card = 4-s.card by omega] at hh

theorem pair_triples_even (g : Finset ι → ℤ) (hg : supported g) (hd : divisible g)
    (s : Finset ι) (hs : s.card = 2) : 2 ∣ mass g s 3 := by
  have h := hd s (Finset.card_pos.mp (by omega)) (by omega)
  have h' := incident_dvd g hd s (by omega)
  rw [levels g hg, mass_too_small g s 1 (by omega)] at h
  rw [above_step g hg, hs] at h'
  rw [hs] at h
  norm_num at h h'
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨6*a-b, by linarith⟩

theorem singleton_congr (g : Finset ι → ℤ) (hg : supported g) (hd : divisible g)
    (s : Finset ι) (hs : s.card = 1) : (mass g s 3 + 2*mass g s 1) % 4 = 0 := by
  have h := hd s (Finset.card_pos.mp (by omega)) (by omega)
  have h' := incident_dvd g hd s (by omega)
  rw [levels g hg, hs] at h
  rw [above_step g hg, hs] at h'
  norm_num at h h'
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  have he : mass g s 3 + 2*mass g s 1 = 4*(8*a-b) := by linarith
  simp [he]

end FoldInc
```
