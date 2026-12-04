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

namespace QuinticFold

def h (K : ℕ) : ℤ := 2 * (((K : ℤ) - 34) / 2)
def excess (n K : ℕ) : ℤ := K - h K * n
def triples (K r : ℕ) (u : ℤ) : ℤ := 40*u - 2*K - 8*u*r
def quints (K r : ℕ) (u : ℤ) : ℤ := 16*u - K - triples K r u
def bmax (n K : ℕ) : ℤ := -(h K / 2) * (n-1 : ℕ)

theorem pair_even {T U : ℤ} (hp : 8 ∣ T + U) (ht : 4 ∣ T + 3*U) :
    2 ∣ T := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := ht
  exact ⟨6*p-q, by linarith⟩

theorem fold_pair {K : ℕ} {a b T : ℤ} (ht : 2 ∣ T)
    (hp : (K : ℤ) + T ≤ 35)
    (hi : (K : ℤ) - 2*a - T ≤ 35) (hj : (K : ℤ) - 2*b - T ≤ 35) :
    h K - 2*min a b ≤ T ∧ T ≤ -(h K) := by
  obtain ⟨t, rfl⟩ := ht
  unfold h
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    omega
  · rw [min_eq_right hba]
    omega

theorem row_congr {a B Q : ℤ} (h₁ : 16 ∣ a+B+Q) (h₂ : 8 ∣ 2*B+4*Q) :
    (B+2*a) % 4 = 0 := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hz : B+2*a = 4*(8*p-q) := by linarith
  simp [hz]

theorem screen_ranges {n K : ℕ} (hn : 5 ≤ n) (hk : 36 ≤ K)
    (hm : 0 ≤ excess n K) : n < 22 ∧ K < 44 := by
  have hh : (K : ℤ)-35 ≤ h K ∧ 2 ≤ h K := by unfold h; omega
  have hnz : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hp : 5*h K ≤ (n : ℤ)*h K :=
    mul_le_mul_of_nonneg_right hnz (by omega)
  have hq : (2 : ℤ)*n ≤ h K*n :=
    mul_le_mul_of_nonneg_right hh.2 (by positivity)
  rw [mul_comm (n : ℤ) (h K)] at hp
  unfold excess at hm
  omega

def shellChar (n l j : ℕ) : ℤ :=
  ((List.range (j+1)).map fun t =>
    if t ≤ l then (-1 : ℤ)^t * j.choose t * (n-j).choose (l-t) else 0).sum

def shell (n K r : ℕ) (u : ℤ) (l : ℕ) : ℤ :=
  16*(n.choose l : ℤ) - K*shellChar n l 1 -
    triples K r u * shellChar n l 3 - quints K r u * shellChar n l 5

def globalOK (n K r : ℕ) (u : ℤ) : Bool :=
  let m := excess n K
  let base := -h K * n.choose 2
  decide (5 ≤ n ∧ r ≤ n ∧ 0 ≤ m ∧
    base - m*(m-1) ≤ 3*triples K r u ∧ 3*triples K r u ≤ base ∧
    (m < n → (bmax n K + 2*h K) % 4 = 0)) &&
  (List.range 5).all fun l =>
    let z := shell n K r u l
    decide (z % 32 = 0 ∧ 0 ≤ z ∧ z ≤ 32*(n.choose l : ℤ))

def checkLayers (n K r : ℕ) (u a B e : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | t+1, l, D =>
    let Q := 16*u*e-a-B
    let v := a*((n-1).choose l : ℤ) + B*shellChar (n-1) l 2 + Q*shellChar (n-1) l 4
    let D' := shell n K r u l - D + 2*v
    let S := shell n K r u (l+1)
    decide (D' % 32 = 0 ∧ 0 ≤ D' ∧ D' ≤ S ∧ D' ≤ 32*((n-1).choose l : ℤ) ∧
      S-D' ≤ 32*((n-1).choose (l+1) : ℤ)) &&
    checkLayers n K r u a B e t (l+1) D'

def lin (n r : ℕ) (a B e : ℤ) : ℤ :=
  if n = 12 then a-2*e else if n = 13 ∧ r = 4 then B+6*a-8*e else a

def checkCase (n K r : ℕ) (u : ℤ) : Bool :=
  if globalOK n K r u then
    let m := (excess n K).toNat
    (List.range (m+1)).all fun x =>
      let a := h K + x
      (List.range (min ((n-1)*x) (m-x) + 1)).all fun y =>
        let B := bmax n K - y
        [0,1].all fun e =>
          if (B+2*a)%4 = 0 && checkLayers n K r u a B e 4 0 0 then
            decide ((n : ℤ)*lin n r a B e > lin n r K (3*triples K r u) r)
          else true
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem quintic_fold_screen :
    ∀ (n : Fin 22) (k : Fin 8) (r : Fin 22) (v : Bool),
      checkCase n (36+k.val) r (if v then -1 else 1) = true := by
  decide +kernel

theorem lin_sum {n r : ℕ} (a B e : Fin n → ℤ) :
    ∑ i, lin n r (a i) (B i) (e i) =
      lin n r (∑ i, a i) (∑ i, B i) (∑ i, e i) := by
  by_cases hn : n = 12 <;> by_cases hr : n = 13 ∧ r = 4 <;>
    simp [lin, hn, hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem no_profile {n K r : ℕ} {u : ℤ}
    (hn : 5 ≤ n) (hk : 36 ≤ K) (hm : 0 ≤ excess n K)
    (hr : r ≤ n) (hu : u = -1 ∨ u = 1) (hg : globalOK n K r u = true)
    (x y : Fin n → ℕ) (e : Fin n → ℤ)
    (hx : ∀ i, x i ≤ (excess n K).toNat)
    (hy : ∀ i, y i ≤ min ((n-1)*x i) ((excess n K).toNat-x i))
    (he : ∀ i, e i = 0 ∨ e i = 1)
    (hc : ∀ i, (bmax n K - y i + 2*(h K + x i)) % 4 = 0)
    (hl : ∀ i, checkLayers n K r u (h K+x i) (bmax n K-y i) (e i) 4 0 0 = true)
    (hs₁ : ∑ i, (h K + x i) = K)
    (hs₃ : ∑ i, (bmax n K - y i) = 3*triples K r u)
    (hsₑ : ∑ i, e i = r) : False := by
  obtain ⟨hn', hk'⟩ := screen_ranges hn hk hm
  have hcase : checkCase n K r u = true := by
    have H := quintic_fold_screen ⟨n,hn'⟩ ⟨K-36,by omega⟩ ⟨r,by omega⟩
    have hK : 36 + (K-36) = K := by omega
    rcases hu with rfl | rfl
    · simpa [hK] using H true
    · simpa [hK] using H false
  simp only [checkCase, hg, ↓reduceIte, List.all_eq_true] at hcase
  have hp (i : Fin n) : lin n r K (3*triples K r u) r <
      n * lin n r (h K+x i) (bmax n K-y i) (e i) := by
    have hh := hcase (x i) (List.mem_range.mpr (by have := hx i; omega))
      (y i) (List.mem_range.mpr (by have := hy i; omega))
      (e i) (by rcases he i with hh | hh <;> simp [hh])
    simpa [hc i, hl i] using hh
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    Finset.univ_nonempty (fun i _ => hp i)
  have hrows := lin_sum (r := r) (fun i : Fin n => h K + x i)
    (fun i : Fin n => bmax n K - y i) e
  rw [hs₁, hs₃, hsₑ] at hrows
  rw [← Finset.mul_sum, hrows] at hsum
  simpa [nsmul_eq_mul] using hsum

end QuinticFold



end Problem
