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

namespace FoldWalsh

theorem kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (2 : ℝ)^Fintype.card ι else 0 := by
  classical
  have H := Finset.prod_one_add (f := fun i => sign (x i) * sign (y i)) (Finset.univ : Finset ι)
  simp only [Finset.powerset_univ, Finset.prod_mul_distrib] at H
  unfold character
  rw [← H]
  have h (i : ι) : 1 + sign (x i) * sign (y i) = if x i = y i then (2 : ℝ) else 0 := by
    cases hx : x i <;> cases hy : y i <;> norm_num [sign]
  simp_rw [h]
  rw [Finset.prod_ite_zero]
  by_cases he : x = y
  · subst y
    simp
  · have hn : ¬ (∀ i ∈ (Finset.univ : Finset ι), x i = y i) :=
      fun H => he (funext fun i => H i (Finset.mem_univ _))
    rw [if_neg hn, if_neg he]

theorem inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s : Finset ι, fourierCoeff f s * character s x = f x := by
  classical
  unfold fourierCoeff average
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y, f y * ∑ s : Finset ι, character s y * character s x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = f x := by
      simp_rw [kernel, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [Cube, Fintype.card_pi, mul_left_comm]

def point {ι : Type*} [DecidableEq ι] (t : Finset ι) : Cube ι := fun i => decide (i ∈ t)

noncomputable def diff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : Cube ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^t.card * f (point t)

theorem char_point {ι : Type*} [DecidableEq ι] (z t : Finset ι) :
    character z (point t) = ∏ i ∈ t, if i ∈ z then (-1 : ℝ) else 1 := by
  simp [character, point, sign, Finset.prod_ite_mem, Finset.inter_comm]

theorem diff_char {ι : Type*} [DecidableEq ι] (s z : Finset ι) :
    diff s (character z) = if s ⊆ z then (2 : ℝ)^s.card else 0 := by
  calc
    _ = ∑ t ∈ s.powerset, ∏ i ∈ t, (if i ∈ z then 1 else -1 : ℝ) := by
      unfold diff
      apply Finset.sum_congr rfl
      intro t _
      rw [char_point, ← Finset.prod_const (s := t) (-1 : ℝ), ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ z <;> norm_num [hi]
    _ = ∏ i ∈ s, (1 + (if i ∈ z then 1 else -1 : ℝ)) := (Finset.prod_one_add s).symm
    _ = ∏ i ∈ s, if i ∈ z then (2 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ z <;> norm_num [hi]
    _ = _ := by
      rw [Finset.prod_ite_zero, Finset.prod_const]
      rfl

theorem diff_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (f : Cube ι → ℝ) :
    diff s f = 2^s.card * ∑ z : Finset ι with s ⊆ z, fourierCoeff f z := by
  calc
    _ = ∑ t ∈ s.powerset, (-1 : ℝ)^t.card *
        ∑ z : Finset ι, fourierCoeff f z * character z (point t) := by simp_rw [inversion]; rfl
    _ = ∑ z : Finset ι, fourierCoeff f z * diff s (character z) := by
      simp_rw [diff, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp_rw [diff_char, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : s ⊆ z <;> simp [h, mul_comm]

theorem diff_even {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f : Cube ι → ℝ) (hf : IsBoolean f) : ∃ z : ℤ, diff s f = 2*(z : ℝ) := by
  classical
  let q (t : Finset ι) : ℤ := if f (point t) = -1 then -1 else 0
  have hq (t : Finset ι) : f (point t) = 2*(q t : ℝ)+1 := by
    rcases hf (point t) with hh | hh <;> norm_num [q, hh]
  have hz : ∑ t ∈ s.powerset, (-1 : ℝ)^t.card = 0 := by
    simpa [diff, character, hs.ne_empty] using diff_char s (∅ : Finset ι)
  refine ⟨∑ t ∈ s.powerset, (-1 : ℤ)^t.card * q t, ?_⟩
  unfold diff
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.mul_sum]
  calc
    _ = ∑ t ∈ s.powerset, (2*((-1 : ℝ)^t.card*(q t : ℝ)) + (-1 : ℝ)^t.card) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hq]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, hz, add_zero]

theorem scaled_super {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (s : Finset ι) (hs : s.Nonempty) (hd : s.card ≤ d+1)
    (f : Cube ι → ℝ) (hf : IsBoolean f) :
    ∃ q : ℤ, (2 : ℝ)^d * (∑ z : Finset ι with s ⊆ z, fourierCoeff f z) =
      2^(d+1-s.card) * (q : ℝ) := by
  obtain ⟨q, hq⟩ := diff_even s hs f hf
  rw [diff_spectral] at hq
  have hpos := hs.card_pos
  have hcard : s.card = (s.card-1)+1 := by omega
  rw [hcard, pow_succ] at hq
  have hhalf : (2 : ℝ)^(s.card-1) * (∑ z : Finset ι with s ⊆ z, fourierCoeff f z) = q := by
    linarith only [hq]
  have hsplit : d+1-s.card + (s.card-1) = d := by omega
  exact ⟨q, by rw [← hhalf, ← mul_assoc, ← pow_add, hsplit]⟩

theorem granularity {ι : Type*} [Fintype ι] (d : ℕ) (f : Cube ι → ℝ)
    (hf : IsBoolean f) (hd : fourierDegree f ≤ d+1) (s : Finset ι) :
    ∃ q : ℤ, (2 : ℝ)^d * fourierCoeff f s = (q : ℝ) := by
  classical
  suffices H : ∀ k : ℕ, ∀ t : Finset ι, Fintype.card ι - t.card = k →
      ∃ q : ℤ, (2 : ℝ)^d * fourierCoeff f t = (q : ℝ) from H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t ht
    by_cases hbig : d+1 < t.card
    · have hz : fourierCoeff f t = 0 := by
        by_contra hn
        have hm : t ∈ (Finset.univ.filter fun z : Finset ι => fourierCoeff f z ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        have hh : t.card ≤ fourierDegree f := Finset.le_sup (f := Finset.card) hm
        omega
      exact ⟨0, by simp [hz]⟩
    let A := (Finset.univ : Finset (Finset ι)).filter (t ⊆ ·)
    have htA : t ∈ A := by simp [A]
    have hall : ∃ q : ℤ, (2 : ℝ)^d * A.sum (fourierCoeff f) = (q : ℝ) := by
      change ∃ q : ℤ, (2 : ℝ)^d * (∑ z : Finset ι with t ⊆ z, fourierCoeff f z) = (q : ℝ)
      rcases t.eq_empty_or_nonempty with h0 | hne
      · subst t
        have HH : ∑ z : Finset ι, fourierCoeff f z = f (fun _ => false) := by
          simpa [character, sign] using inversion f (fun _ => false)
        rcases hf (fun _ => false) with hx | hx
        · exact ⟨-(2:ℤ)^d, by simp [HH, hx]⟩
        · exact ⟨(2:ℤ)^d, by simp [HH, hx]⟩
      · obtain ⟨q,hq⟩ := scaled_super d t hne (by omega) f hf
        exact ⟨(2:ℤ)^(d+1-t.card)*q, by simpa using hq⟩
    obtain ⟨q, hq⟩ := hall
    rw [Finset.mul_sum] at hq
    let G (z : Finset ι) := (2 : ℝ)^d * fourierCoeff f z
    have hz (z : Finset ι) (hm : z ∈ A.erase t) : G z = (⌊G z⌋ : ℝ) := by
      obtain ⟨hne, hzA⟩ := Finset.mem_erase.mp hm
      have hsub : t ⊆ z := (Finset.mem_filter.mp hzA).2
      have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
      have hbound := Finset.card_le_univ z
      obtain ⟨v,hv⟩ := ih (Fintype.card ι - z.card) (by omega) z rfl
      change G z = (v : ℝ) at hv
      rw [hv, Int.floor_intCast]
    have he := Finset.sum_congr (s₁ := A.erase t) rfl hz
    have hsum := Finset.sum_erase_add A G htA
    change A.sum G = (q : ℝ) at hq
    rw [he, hq] at hsum
    refine ⟨q - ∑ z ∈ A.erase t, ⌊G z⌋, ?_⟩
    rw [Int.cast_sub, Int.cast_sum]
    change G t = _
    linarith only [hsum]

theorem super_divides {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (s : Finset ι) (hs : s.Nonempty) (hd : s.card ≤ d+1)
    (f : Cube ι → ℝ) (hf : IsBoolean f) (g : Finset ι → ℤ)
    (hg : ∀ z, (g z : ℝ) = 2^d * fourierCoeff f z) :
    (2 : ℤ)^(d+1-s.card) ∣ ∑ z : Finset ι with s ⊆ z, g z := by
  obtain ⟨q,hq⟩ := scaled_super d s hs hd f hf
  refine ⟨q, ?_⟩
  have hh : (∑ z : Finset ι with s ⊆ z, (g z : ℝ)) = 2^(d+1-s.card)*(q : ℝ) := by
    simp_rw [hg]
    rw [← Finset.mul_sum]
    exact hq
  exact_mod_cast hh

theorem quintic_integer_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (hd : fourierDegree f ≤ 5) :
    ∃ g : Finset ι → ℤ, (∀ s, (g s : ℝ) = 16 * fourierCoeff f s) ∧
      ∀ s : Finset ι, s.Nonempty → s.card ≤ 5 →
        (2 : ℤ)^(5-s.card) ∣ ∑ z : Finset ι with s ⊆ z, g z := by
  choose g hg using granularity 4 f hf hd
  refine ⟨g, fun s => ?_, fun s hs hcard => super_divides 4 s hs hcard f hf g (fun z => (hg z).symm)⟩
  norm_num only [show (2 : ℝ)^4 = 16 by norm_num] at hg
  exact (hg s).symm

end FoldWalsh

#check Equiv.sum_comp
#check Finset.card_sdiff_of_subset
#check Finset.dvd_sum
#check Finset.insert_subset_iff
#check Even.neg_one_pow
#check Finset.prod_neg
#check Finset.sum_ite_mem
#check Finset.card_insert_of_notMem



end Problem
