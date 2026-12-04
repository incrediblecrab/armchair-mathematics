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


-- from e01/library/l00
private def weight7 (x : Cube (Fin 7)) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

private def dualCoeff7 (s : Finset (Fin 7)) : ℤ :=
  if s.card ≤ 3 then 0 else if s.card ≤ 5 then 1 else 3

private def intChar7 (s : Finset (Fin 7)) (x : Cube (Fin 7)) : ℤ :=
  ∏ i ∈ s, if x i then (-1 : ℤ) else 1

private def separator7 (x : Cube (Fin 7)) : ℤ :=
  ∑ s : Finset (Fin 7), dualCoeff7 s * intChar7 s x

private def margin7 (x : Cube (Fin 7)) : ℤ :=
  if weight7 x = 0 then separator7 x else
    if weight7 x = 1 then -separator7 x else -|separator7 x|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem margin7_sum : ∑ x : Cube (Fin 7), margin7 x = 48 := by
  decide +kernel

private theorem intChar7_cast (s : Finset (Fin 7)) (x : Cube (Fin 7)) :
    (intChar7 s x : ℝ) = character s x := by
  simp only [intChar7, character, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h : x i <;> simp [sign]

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

set_option maxHeartbeats 1500000 in
theorem seven_sensitive_not_cubic (f : Cube (Fin 7) → ℝ) (hf : IsBoolean f)
    (h0 : ∀ x, weight7 x = 0 → f x = 1)
    (h1 : ∀ x, weight7 x = 1 → f x = -1) :
    ¬ fourierDegree f ≤ 3 := by
  intro hd
  have vanish (s : Finset (Fin 7)) (hs : 3 < s.card) :
      ∑ x, f x * character s x = 0 :=
    raw_vanish_above_degree inferInstance f s (lt_of_le_of_lt hd hs)
  have expand (x : Cube (Fin 7)) :
      (separator7 x : ℝ) = ∑ s, (dualCoeff7 s : ℝ) * character s x := by
    simp only [separator7, Int.cast_sum, Int.cast_mul, intChar7_cast]
  have orth : ∑ x, f x * (separator7 x : ℝ) = 0 := by
    calc
      _ = ∑ s : Finset (Fin 7), (dualCoeff7 s : ℝ) * ∑ x, f x * character s x := by
        simp_rw [expand, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        by_cases hs : s.card ≤ 3
        · simp [dualCoeff7, hs]
        · simp [vanish s (Nat.lt_of_not_ge hs)]
  have lower (x : Cube (Fin 7)) : (margin7 x : ℝ) ≤ f x * (separator7 x : ℝ) := by
    by_cases h : weight7 x = 0
    · simp [margin7, h, h0 x h]
    by_cases k : weight7 x = 1
    · simp [margin7, h, k, h1 x k]
    simp only [margin7, h, k, if_false, Int.cast_neg, Int.cast_abs]
    rcases hf x with hx | hx
    · rw [hx, neg_one_mul]
      exact neg_le_neg (le_abs_self _)
    · rw [hx, one_mul]
      exact neg_abs_le _
  have bad := Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower x)
  rw [← Int.cast_sum, margin7_sum, orth] at bad
  norm_num at bad

-- from e01/library/l01
theorem restriction_shell_elim (p q r t b₀ b₁ b₂ b₃ e₀ e₂ e₄ : ℝ)
    (h₀ : p - b₀ = e₀ + e₂ + e₄)
    (h₁ : q + p - b₁ = 11 * e₀ + 7 * e₂ + 3 * e₄)
    (h₂ : r + q - b₂ = 55 * e₀ + 19 * e₂ - e₄)
    (h₃ : t + r - b₃ = 165 * e₀ + 21 * e₂ - 11 * e₄) :
    -50 * p + 20 * q - 6 * r + t = -77 * b₀ + 27 * b₁ - 7 * b₂ + b₃ := by
  linear_combination -77 * h₀ + 27 * h₁ - 7 * h₂ + h₃

-- from e01/library/l02
def profile13Inc (A : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ :=
  ∑ s ∈ A, if i ∈ s then 1 else 0

theorem profile13Inc_sum (A : Finset (Finset (Fin 13))) (k : ℕ)
    (hk : ∀ s ∈ A, s.card = k) :
    ∑ i, profile13Inc A i = A.card * k := by
  classical
  unfold profile13Inc
  rw [Finset.sum_comm]
  calc
    _ = ∑ _s ∈ A, k := by
      apply Finset.sum_congr rfl
      intro s hs
      simpa [Finset.sum_boole] using hk s hs
    _ = _ := by simp

theorem profile13Inc_bounds (A : Finset (Finset (Fin 13))) (i : Fin 13) :
    profile13Inc A i ≤ A.card ∧
      ((∀ s ∈ A, s.card = 1) → profile13Inc A i ≤ 1) := by
  classical
  have he : profile13Inc A i = (A.filter (fun s => i ∈ s)).card := by
    simp [profile13Inc, Finset.sum_boole]
  rw [he]
  refine ⟨Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
  intro hk
  have hsub : A.filter (fun s => i ∈ s) ⊆ ({{i}} : Finset (Finset (Fin 13))) := by
    intro s hs
    obtain ⟨hsA, hi⟩ := Finset.mem_filter.mp hs
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hk s hsA)
    have hij : i = j := by simpa using hi
    simp [hij]
  simpa using Finset.card_le_card hsub

-- from e01/library/l03
theorem profile13_walsh_obstruction (a b c d : Fin 13 → ℕ)
    (ha : ∀ i, a i ≤ 1) (hd : ∀ i, d i ≤ 10)
    (hA : ∑ i, a i = 3) (hB : ∑ i, b i = 24) (hD : ∑ i, d i = 40) :
    ¬ ∀ i, ∃ u v w : ℝ,
      (a i : ℝ) = u + v + w ∧
      (b i : ℝ) + a i - 3 = 12*u + 8*v + 4*w ∧
      (c i : ℝ) + b i - 12 = 66*u + 26*v + 2*w ∧
      (d i : ℝ) + c i - 10 = 220*u + 40*v - 12*w := by
  intro hfit
  have hpoint (i : Fin 13) : 12 + 12 * a i ≤ d i + 6 * b i := by
    obtain ⟨u,v,w,h0,h1,h2,h3⟩ := hfit i
    have hr : (d i : ℝ) + 27 * b i = 19 + 7 * c i + 77 * a i := by
      linarith only [h0,h1,h2,h3]
    have hn : d i + 27 * b i = 19 + 7 * c i + 77 * a i := by
      exact_mod_cast hr
    have hda := hd i
    have haa := ha i
    by_cases h : a i = 0
    · by_cases hb : 2 ≤ b i
      · omega
      · have hb' : b i = 1 := by omega
        have hc : 2 ≤ c i := by omega
        omega
    · have hb : 4 ≤ b i := by omega
      omega
  have hsum : ∑ i, (12 + 12 * a i) ≤ ∑ i, (d i + 6 * b i) :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  norm_num [Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB, hD] at hsum

-- from e01/library/l04
theorem quartic_reverse_cost {a v : ℤ}
    (hmin : 8 ≤ v) (hmean : 8 * a ≤ v)
    (hgap : a = 1 → 12 ≤ v) :
    4 ≤ 3 * (a * a - a) + (v - 8 * a) := by
  by_cases h1 : a = 1
  · have hh := hgap h1
    subst a
    omega
  by_cases h0 : a ≤ 0
  · nlinarith [mul_self_nonneg a]
  · have ha : 2 ≤ a := by omega
    have hh : 0 ≤ (a - 2) * (a + 1) := mul_nonneg (by omega) (by omega)
    nlinarith

-- from e01/library/l05
set_option maxHeartbeats 2000000 in
theorem quartic_endpoint_screen
    {u v A B r s t d1 d2 d3 d4 W2 W3 : ℤ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : (u = 1 ∧ A = r) ∨ (u = -1 ∧ A = -r ∧ r ≤ t))
    (hB : (v = -1 ∧ B = s) ∨ (v = 1 ∧ B = -s ∧ s ≤ t))
    (h1 : d1 = 3 * (u - v) - A - B)
    (h2 : d2 = 4 * (u + v) - A + B)
    (h3 : d3 = A + B - u + v)
    (h4 : d4 = A - B - 2 * (u + v))
    (h2p : 2 * d2 ≤ W2) (h2n : -(2 * d2) ≤ W2)
    (h3p : 2 * d3 ≤ W3) (h3n : -(2 * d3) ≤ W3)
    (hbudget : 22 * d1 + 2 * W2 + W3 + 4 * t ≤ 256)
    (hpos : 1080 * d1 + 900 * d2 + 750 * d3 + 625 * d4 ≤ 5184)
    (hneg : -5184 ≤ -(1080 * d1) + 900 * d2 - 750 * d3 + 625 * d4) :
    d1 ≤ 8 := by
  have hw2 : 0 ≤ W2 := by omega
  have hw3 : 0 ≤ W3 := by omega
  by_contra! h
  rcases hA with ⟨hu, hA⟩ | ⟨hu, hA, hrt⟩ <;>
    rcases hB with ⟨hv, hB⟩ | ⟨hv, hB, hst⟩ <;>
    by_cases h9 : d1 ≤ 9 <;>
    by_cases heq : r = s <;>
    by_cases hlt : r < s <;> omega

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



end Problem
