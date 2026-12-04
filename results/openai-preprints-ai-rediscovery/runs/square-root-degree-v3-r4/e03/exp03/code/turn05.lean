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

private theorem graph15_shell_bound {u h₁ h₂ h₃ h₄ h₅ K : ℤ}
    (hu : -1 ≤ u) (b₂ : h₂ ≤ 105) (b₄ : h₄ ≤ 1365) (b₅ : h₅ ≤ 3003)
    (eK : K = -45*u + 17*h₁ - 5*h₂ + h₃)
    (e₄ : h₄ = -210*u + 84*h₁ - 28*h₂ + 7*h₃)
    (e₅ : h₅ = -924*u + 350*h₁ - 105*h₂ + 20*h₃) :
    K ≤ 168 ∧ (2 ∣ K → 5 ∣ h₁ → 5 ∣ h₂ → 5 ∣ h₃ → K ≤ 160) := by
  have he : 154*K = 7*h₅ + 2*h₄ - 42*u + 21*h₂ := by
    rw [eK, e₄, e₅]
    ring
  omega

private def g15Supp {ι : Type*} [Fintype ι] (x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i = true)

private def g15Equiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Cube ι ≃ Finset ι where
  toFun := g15Supp
  invFun := fun s i => decide (i ∈ s)
  left_inv x := by
    funext i
    cases h : x i <;> simp [g15Supp, h]
  right_inv s := by ext i; simp [g15Supp]

private def g15Char {ι : Type*} (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i ∈ s, if x i then (-1 : ℤ) else 1

private theorem g15Char_cast {ι : Type*} (s : Finset ι) (x : Cube ι) :
    (g15Char s x : ℝ) = character s x := by
  simp only [g15Char, character, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h : x i <;> simp [sign]

private theorem g15split {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (f : Finset ι → ℤ) (hd : Disjoint s t) :
    ∑ a ∈ (s ∪ t).powerset, f a =
      ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, f (a ∪ b) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    have hd' : Disjoint s t := hd.mono_left (Finset.subset_insert _ _)
    have hit : i ∉ t := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
    have hi' : i ∉ s ∪ t := fun h => (Finset.mem_union.mp h).elim hi hit
    simp only [Finset.insert_union, Finset.sum_powerset_insert hi',
      Finset.sum_powerset_insert hi]
    rw [ih (f := f) hd', ih (f := fun a => f (insert i a)) hd']

private def g15Rad (c : ℕ → ℤ) (p m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (p+1), p.choose j •
    ∑ k ∈ Finset.range (m+1), m.choose k • (c (j+k) * (-1)^k)

private theorem g15Rad_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Cube ι) (c : ℕ → ℤ) :
    ∑ s : Finset ι, c s.card * g15Char s x =
      g15Rad c (Fintype.card ι - (g15Supp x).card) (g15Supp x).card := by
  let m := g15Supp x
  let p := Finset.univ \ m
  have hd : Disjoint p m := Finset.disjoint_left.mpr fun _ hp hm =>
    (Finset.mem_sdiff.mp hp).2 hm
  have hall : p ∪ m = Finset.univ := by
    ext i
    by_cases h : i ∈ m <;> simp [p, h]
  have hpCard : p.card = Fintype.card ι - m.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ m), Finset.card_univ]
  have entry (a b : Finset ι) (ha : a ∈ p.powerset) (hb : b ∈ m.powerset) :
      c (a ∪ b).card * g15Char (a ∪ b) x =
        c (a.card + b.card) * (-1)^b.card := by
    have ha' := Finset.mem_powerset.mp ha
    have hb' := Finset.mem_powerset.mp hb
    have hab : Disjoint a b := hd.mono ha' hb'
    have h₁ : g15Char a x = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hn := (Finset.mem_sdiff.mp (ha' hi)).2
      cases h : x i with
      | false => simp
      | true => exact (hn (by simp [m, g15Supp, h])).elim
    have h₂ : g15Char b x = (-1 : ℤ)^b.card := by
      unfold g15Char
      calc
        _ = ∏ _i ∈ b, (-1 : ℤ) := by
          apply Finset.prod_congr rfl
          intro i hi
          have hx : x i = true := (Finset.mem_filter.mp (hb' hi)).2
          simp [hx]
        _ = _ := by simp
    have h₃ : g15Char (a ∪ b) x = g15Char a x * g15Char b x :=
      Finset.prod_union hab
    rw [Finset.card_union_of_disjoint hab, h₃, h₁, h₂, one_mul]
  let inner (j : ℕ) : ℤ :=
    ∑ k ∈ Finset.range (m.card+1), m.card.choose k • (c (j+k) * (-1)^k)
  calc
    _ = ∑ s ∈ (p ∪ m).powerset, c s.card * g15Char s x := by
      rw [hall, Finset.powerset_univ]
    _ = ∑ a ∈ p.powerset, ∑ b ∈ m.powerset, c (a.card+b.card) * (-1)^b.card := by
      rw [g15split p m _ hd]
      exact Finset.sum_congr rfl fun a ha =>
        Finset.sum_congr rfl fun b hb => entry a b ha hb
    _ = ∑ a ∈ p.powerset, inner a.card := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_powerset_apply_card
        (fun k => c (a.card+k) * (-1 : ℤ)^k) (x := m)
    _ = g15Rad c p.card m.card := Finset.sum_powerset_apply_card inner
    _ = _ := by rw [hpCard]

private def g15C : ℕ → ℤ
  | 1 => 77
  | 9 => -3
  | 11 => 6
  | 13 => 4
  | 15 => -126
  | _ => 0

private def g15Q : ℕ → ℤ
  | 0 => -42
  | 2 => 21
  | 4 => 2
  | 5 => 7
  | 10 => -7
  | 11 => -2
  | 13 => -21
  | 15 => 42
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem g15tab : ∀ w : Fin 16,
    g15Rad g15C (15-w.val) w.val = 128 * g15Q w.val := by decide +kernel

private theorem g15abs :
    ∑ x : Cube (Fin 15), |g15Q (g15Supp x).card| = 51996 := by
  calc
    _ = ∑ s : Finset (Fin 15), |g15Q s.card| :=
      (g15Equiv (Fin 15)).sum_comp (fun s => |g15Q s.card|)
    _ = ∑ k ∈ Finset.range 16, (15 : ℕ).choose k • |g15Q k| := by
      simpa only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] using
        (Finset.sum_powerset_apply_card (fun k => |g15Q k|)
          (x := (Finset.univ : Finset (Fin 15))))
    _ = _ := by decide +kernel

private theorem g15point (x : Cube (Fin 15)) :
    ∑ s : Finset (Fin 15), (g15C s.card : ℝ) * character s x =
      128 * (g15Q (g15Supp x).card : ℝ) := by
  have hw := Finset.card_le_univ (g15Supp x)
  rw [Fintype.card_fin] at hw
  have hh := g15Rad_eval x g15C
  rw [Fintype.card_fin] at hh
  have hz := hh.trans (g15tab ⟨(g15Supp x).card, Nat.lt_succ_of_le hw⟩)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, g15Char_cast] using
    congrArg (fun z : ℤ => (z : ℝ)) hz

private theorem g15score (f : Cube (Fin 15) → ℝ) (hd : fourierDegree f ≤ 7) :
    ∑ s : Finset (Fin 15), (g15C s.card : ℝ) * fourierCoeff f s =
      77 * singletonSum f := by
  classical
  have low : ∀ i : Fin 8, i.val ≠ 1 → g15C i.val = 0 := by decide
  have hc (s : Finset (Fin 15)) :
      (g15C s.card : ℝ) * fourierCoeff f s =
        if s.card = 1 then 77 * fourierCoeff f s else 0 := by
    by_cases h : s.card = 1
    · simp [h, g15C]
    rw [if_neg h]
    by_cases k : s.card ≤ 7
    · simp [low ⟨s.card, by omega⟩ h]
    · have hz : fourierCoeff f s = 0 := by
        by_contra hn
        have hm : s ∈ (Finset.univ.filter fun t : Finset (Fin 15) => fourierCoeff f t ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        have hl : s.card ≤ fourierDegree f := Finset.le_sup (f := Finset.card) hm
        omega
      simp [hz]
  simp_rw [hc]
  rw [← Finset.sum_filter, singletonSum, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun i _ => ({i} : Finset (Fin 15)))
  · simp
  · simp
  · intro s hs
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
    exact ⟨i, Finset.mem_univ _, hi.symm⟩
  · simp

private theorem g15changeAvg {α : Type*} {i : Fintype α} (j : Fintype α) (g : α → ℝ) :
    @average α i g = (@Fintype.card α j : ℝ)⁻¹ * (@Finset.univ α j).sum g := by
  cases Subsingleton.elim i j
  rfl

private theorem g15raw (f : Cube (Fin 15) → ℝ) (s : Finset (Fin 15)) :
    fourierCoeff f s = (32768 : ℝ)⁻¹ * ∑ x, f x * character s x := by
  have hc : (Fintype.card (Cube (Fin 15)) : ℝ) = 32768 := by
    norm_num [Cube, Fintype.card_pi]
  calc
    _ = (Fintype.card (Cube (Fin 15)) : ℝ)⁻¹ * ∑ x, f x * character s x := by
      unfold fourierCoeff
      exact g15changeAvg _ _
    _ = _ := congrArg (fun z : ℝ => z⁻¹ * ∑ x, f x * character s x) hc

private theorem g15arith {a t : ℝ}
    (he : 77 * a = (32768 : ℝ)⁻¹ * t) (hb : t ≤ 128 * 51996) :
    a ≤ 12999 / 4928 := by
  linarith

theorem fifteen_cube_septics_bound (f : Cube (Fin 15) → ℝ)
    (hf : IsBoolean f) (hd : fourierDegree f ≤ 7) :
    singletonSum f ≤ 12999 / 4928 := by
  have he : 77 * singletonSum f =
      (32768 : ℝ)⁻¹ * ∑ x, f x * (128 * (g15Q (g15Supp x).card : ℝ)) := by
    rw [← g15score f hd]
    simp_rw [g15raw, ← g15point, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have bound (x : Cube (Fin 15)) :
      f x * (128 * (g15Q (g15Supp x).card : ℝ)) ≤
        128 * (|g15Q (g15Supp x).card| : ℤ) := by
    rw [Int.cast_abs]
    rcases hf x with h | h
    · rw [h]
      linarith [neg_abs_le (g15Q (g15Supp x).card : ℝ)]
    · rw [h]
      linarith [le_abs_self (g15Q (g15Supp x).card : ℝ)]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [← Finset.mul_sum, ← Int.cast_sum, g15abs] at hb
  exact g15arith he (by simpa only [Int.cast_ofNat] using hb)

theorem fifteen_cube_septics_no_seed (f : Cube (Fin 15) → ℝ)
    (hf : IsBoolean f) (hd : fourierDegree f ≤ 7) :
    singletonSum f < Real.sqrt 7 := by
  have hn : (12999 : ℝ) / 4928 < Real.sqrt 7 := by
    by_contra! h
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg (7 : ℝ)) h
    nlinarith only [hh, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  exact lt_of_le_of_lt (fifteen_cube_septics_bound f hf hd) hn



end Problem
