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

-- from e03/library/l00
namespace CubicPilot

private def popAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x % 2 + popAux k (x / 2)

def wt (x : ℕ) : ℕ := popAux 9 x

def masks : List ℕ := (List.range 512).filter fun s => wt s == 1 || wt s == 3

def orbit (s t : ℕ) : ℕ :=
  (if wt s = 1 ∧ wt t = 1 then 0 else if wt s = 3 ∧ wt t = 3 then 4 else 2) +
    wt (s &&& t)

def wal (x s : ℕ) : ℤ := if wt (x &&& s) % 2 = 0 then 1 else -1

private def pairs (c : Fin 8) : List (ℕ × ℕ) :=
  masks.flatMap fun s => (masks.filter fun t => orbit s t == c.val).map fun t => (s,t)

def entry (x y : ℕ) (c : Fin 8) : ℤ :=
  ((pairs c).map fun p => wal x p.1 * wal y p.2).sum

def three (x y z : ℕ) (c : Fin 8) : ℤ := entry x y c + entry x z c + entry y z c

def objRow (c : Fin 8) : ℤ := if c = 0 then 72 else if c = 1 then 9 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certInt (c : Fin 8) :
    3920 * objRow c =
    -4365 * entry 0 0 c - 4347 * entry 1 1 c - 756 * entry 7 7 c -
    1008 * three 0 3 255 c - 13248 * three 0 3 510 c -
    3780 * three 1 7 127 c - 1512 * three 1 15 497 c := by
  revert c
  decide +kernel

noncomputable def dot (v : Fin 8 → ℤ) (m : Fin 8 → ℝ) : ℝ := ∑ c, (v c : ℝ) * m c

theorem certificate (m : Fin 8 → ℝ) :
    10080 - 3920 * dot objRow m =
      1008 * (1 + dot (three 0 3 255) m) + 13248 * (1 + dot (three 0 3 510) m) +
      3780 * (1 + dot (three 1 7 127) m) + 1512 * (1 + dot (three 1 15 497) m) -
      4365 * (1 - dot (entry 0 0) m) - 4347 * (1 - dot (entry 1 1) m) -
      756 * (1 - dot (entry 7 7) m) := by
  have hc (c : Fin 8) :
      3920 * ((objRow c : ℤ) : ℝ) =
      -4365 * (entry 0 0 c : ℝ) - 4347 * (entry 1 1 c : ℝ) - 756 * (entry 7 7 c : ℝ) -
      1008 * (three 0 3 255 c : ℝ) - 13248 * (three 0 3 510 c : ℝ) -
      3780 * (three 1 7 127 c : ℝ) - 1512 * (three 1 15 497 c : ℝ) := by
    exact_mod_cast certInt c
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl
    (fun c _ => congrArg (fun r : ℝ => r * m c) (hc c))
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  unfold dot
  linarith only [h]

theorem bound (m : Fin 8 → ℝ) (hd : ∀ x, dot (entry x x) m = 1)
    (ht : ∀ x y z, 0 ≤ 1 + dot (three x y z) m) : dot objRow m ≤ 18 / 7 := by
  have h := certificate m
  rw [hd, hd, hd] at h
  linarith only [h, ht 0 3 255, ht 0 3 510, ht 1 7 127, ht 1 15 497]

theorem triangle_sos {R : Type*} [CommRing R] (u v w : R) :
    let q := 1 + u*v + u*w + v*w
    q*q - 4*q =
      (u^2-1)*(v+w)^2 + (v^2-1)*(w^2+2*u*w+1) + (w^2-1)*(2*u*v+2) := by
  dsimp
  ring

theorem square_to_convolution {α γ R : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    [CommRing R] (idx : α → α → γ) (e : γ) (w : α → R) (v : γ → R) (a : α → R)
    (h : ∀ i j, v (idx i j) = w i * w j) (he : v e = 1) :
    (∑ i, a i * w i)^2 - 1 =
      ∑ t, v t * ((∑ i, ∑ j, if idx i j = t then a i*a j else 0) -
        (if e = t then 1 else 0)) := by
  have exchange (b : γ → α → α → R) :
      (∑ t, ∑ i, ∑ j, b t i j) = ∑ i, ∑ j, ∑ t, b t i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  calc
    _ = (∑ i, ∑ j, v (idx i j) * (a i * a j)) - v e := by
      rw [he, pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [h]
      ring
    _ = _ := by
      symm
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero, mul_one]
      rw [exchange]
      simp

end CubicPilot

-- from e04/library/l00
namespace BiasBarrier

noncomputable def prob {I : Type*} [Fintype I] (g : Cube I → ℝ) (p : I → ℝ) : ℝ := by
  classical
  exact ∑ x : Cube I, ((1 - g x) / 2) * ∏ i, (if x i then p i else 1 - p i)

noncomputable def partialAt {I : Type*} [Fintype I] (g : Cube I → ℝ) (p : I → ℝ)
    (i : I) : ℝ := by
  classical
  exact prob g (Function.update p i 1) - prob g (Function.update p i 0)

noncomputable def supp {I : Type*} [Fintype I] (g : Cube I → ℝ) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (fun s => fourierCoeff g s ≠ 0)

noncomputable def inc {I : Type*} [Fintype I] (g : Cube I → ℝ) (μ : Finset I → ℝ)
    (i : I) : ℝ := by
  classical
  exact ∑ s ∈ supp g, if i ∈ s then μ s else 0

def Certified {I : Type*} [Fintype I] (g : Cube I → ℝ) (p W : I → ℝ) (B : ℝ) : Prop :=
  ∃ (μ : Finset I → ℝ) (c : I → ℝ),
    (∀ s ∈ supp g, 0 ≤ μ s) ∧ (∑ s ∈ supp g, μ s) = 1 ∧
    (∀ i, |partialAt g p i| * Real.sqrt (W i) = c i * Real.sqrt (inc g μ i)) ∧
    (∑ i, (c i)^2) ≤ B

theorem inc_nonneg {I : Type*} [Fintype I] {g : Cube I → ℝ} {μ : Finset I → ℝ}
    (hμ : ∀ s ∈ supp g, 0 ≤ μ s) (i : I) : 0 ≤ inc g μ i := by
  classical
  unfold inc
  exact Finset.sum_nonneg fun s hs => by split_ifs <;> simp_all

theorem row_contraction {I : Type*} [Fintype I] {g : Cube I → ℝ} {p W : I → ℝ}
    {B : ℝ} (hc : Certified g p W B) (hW : ∀ i, 0 ≤ W i) (hB : 0 ≤ B)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {K : ℝ}
    (hK : ∀ s ∈ supp g, (∑ i ∈ s, w i) ≤ K) :
    (∑ i, |partialAt g p i| * Real.sqrt (W i * w i)) ≤ Real.sqrt (B * K) := by
  classical
  obtain ⟨μ, c, hμ, hmass, hc, hcs⟩ := hc
  have hp := inc_nonneg hμ
  have ex :
      (∑ i, inc g μ i * w i) = ∑ s ∈ supp g, μ s * ∑ i ∈ s, w i := by
    simp only [inc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    simp
  have cost : (∑ i, inc g μ i * w i) ≤ K := by
    rw [ex]
    calc
      _ ≤ ∑ s ∈ supp g, μ s * K :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hK s hs) (hμ s hs)
      _ = K := by rw [← Finset.sum_mul, hmass, one_mul]
  let z (i : I) := Real.sqrt (inc g μ i) * Real.sqrt (w i)
  have hz (i : I) : z i ^ 2 = inc g μ i * w i := by
    simp [z, mul_pow, Real.sq_sqrt (hp i), Real.sq_sqrt (hw i)]
  have he (i : I) : |partialAt g p i| * Real.sqrt (W i * w i) = c i * z i := by
    rw [Real.sqrt_mul (hW i), ← mul_assoc, hc i, mul_assoc]
  simp_rw [he]
  have cs : (∑ i, c i * z i)^2 ≤ (∑ i, (c i)^2) * ∑ i, (z i)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c z
  have hzs : (∑ i, (z i)^2) ≤ K := by simpa only [hz] using cost
  have hs := cs.trans (mul_le_mul hcs hzs (Finset.sum_nonneg fun i _ => sq_nonneg (z i)) hB)
  calc
    _ ≤ Real.sqrt ((∑ i, c i * z i)^2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ _ := Real.sqrt_le_sqrt hs

theorem rates_ordered {J : Type*} [Fintype J] [Nonempty J]
    (I : J → Type*) [∀ j, Fintype (I j)] (t : ∀ j, I j → J)
    (a : ∀ j, I j → ℝ) (ha : ∀ j i, 0 ≤ a j i)
    (b v : J → ℝ) (hb : ∀ j, 0 < b j) (hv : ∀ j, 0 < v j) {rate ρ : ℝ}
    (hl : ∀ j, rate * v j ≤ ∑ i, a j i * v (t j i))
    (hu : ∀ j, (∑ i, a j i * b (t j i)) ≤ ρ * b j) :
    rate ≤ ρ := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset J)
    (fun k => v k / b k) Finset.univ_nonempty
  have h (k : J) : v k ≤ (v j / b j) * b k :=
    (div_le_iff₀ (hb k)).mp (hj k (Finset.mem_univ _))
  have hr : 0 ≤ v j / b j := div_nonneg (hv j).le (hb j).le
  have hh : rate * v j ≤ ρ * v j := calc
    _ ≤ _ := hl j
    _ ≤ ∑ i, a j i * ((v j / b j) * b (t j i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (ha j i)
    _ = (v j / b j) * ∑ i, a j i * b (t j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (v j / b j) * (ρ * b j) := mul_le_mul_of_nonneg_left (hu j) hr
    _ = ρ * v j := by field_simp [ne_of_gt (hb j)] <;> ring
  exact le_of_not_gt fun hn => (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hn (hv j))

theorem certified_rates {J : Type*} [Fintype J] [Nonempty J]
    (I : J → Type*) [∀ j, Fintype (I j)] (t : ∀ j, I j → J)
    (g : ∀ j, Cube (I j) → ℝ) (p W w v : J → ℝ)
    (hW : ∀ j, 0 < W j) (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 < v j)
    (hc : ∀ j, Certified (g j) (fun i => p (t j i)) (fun i => W (t j i)) (W j))
    {rate δ : ℝ} (hrate : 0 ≤ rate) (hδ : 0 ≤ δ)
    (hl : ∀ j, rate * v j ≤
      ∑ i, |partialAt (g j) (fun k => p (t j k)) i| * v (t j i))
    (hd : ∀ j, ∀ s ∈ supp (g j), (∑ i ∈ s, w (t j i)) ≤ δ * w j) :
    rate ^ 2 ≤ δ := by
  let b : J → ℝ := fun j => Real.sqrt (W j * w j)
  have hb (j : J) : 0 < b j := Real.sqrt_pos.2 (mul_pos (hW j) (hw j))
  have hu (j : J) :
      (∑ i, |partialAt (g j) (fun k => p (t j k)) i| * b (t j i)) ≤
        Real.sqrt δ * b j := calc
    _ ≤ Real.sqrt (W j * (δ * w j)) :=
      row_contraction (hc j) (fun i => (hW (t j i)).le) (hW j).le
        (fun i => w (t j i)) (fun i => (hw (t j i)).le) (hd j)
    _ = _ := by
      rw [show W j * (δ * w j) = δ * (W j * w j) by ring, Real.sqrt_mul hδ]
  have hh := rates_ordered I t (fun j i => |partialAt (g j) (fun k => p (t j k)) i|)
    (fun _ _ => abs_nonneg _) b v hb hv hl hu
  nlinarith only [Real.sq_sqrt hδ,
    mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (Real.sqrt_nonneg δ) hrate)]

theorem certified_of_budget {I : Type*} [Fintype I] {g : Cube I → ℝ} {p W : I → ℝ}
    {B : ℝ} (μ : Finset I → ℝ) (hμ : ∀ s ∈ supp g, 0 ≤ μ s)
    (hmass : (∑ s ∈ supp g, μ s) = 1) (hW : ∀ i, 0 ≤ W i)
    (hzero : ∀ i, inc g μ i = 0 → partialAt g p i = 0)
    (hcost : (∑ i, (partialAt g p i)^2 * W i / inc g μ i) ≤ B) :
    Certified g p W B := by
  classical
  let c (i : I) := |partialAt g p i| * Real.sqrt (W i) / Real.sqrt (inc g μ i)
  refine ⟨μ, c, hμ, hmass, ?_, ?_⟩
  · intro i
    by_cases hz : inc g μ i = 0
    · simp [c, hz, hzero i hz]
    · have hp : 0 < inc g μ i := lt_of_le_of_ne (inc_nonneg hμ i) (Ne.symm hz)
      exact (div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hp))).symm
  · simpa only [c, div_pow, mul_pow, sq_abs, Real.sq_sqrt (hW _),
      Real.sq_sqrt (inc_nonneg hμ _)] using hcost

end BiasBarrier

namespace OrbitReduction
open Classical
noncomputable section

private def splitCube (I J : Type*) : Cube (I ⊕ J) ≃ Cube I × Cube J where
  toFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := by cases p; rfl

private theorem avg_inst {α : Type*} (i j : Fintype α) (g : α → ℝ) :
    @average α i g = @average α j g := by
  rw [Subsingleton.elim i j]

private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) :
    average (fun x => g (e x)) = average g := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

private theorem avg_pair {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β → ℝ) :
    average (fun p : α × β => g p.1 p.2) = average (fun b => average (fun a => g a b)) := by
  unfold average
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  ring

private theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [average, nsmul_eq_mul, hn]

private theorem avg_split {I J : Type*} [Fintype I] [Fintype J]
    (g : Cube I → Cube J → ℝ) :
    average (fun x : Cube (I ⊕ J) => g (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      average (fun u => average (fun y => g y u)) :=
  (avg_equiv (splitCube I J) (fun p => g p.1 p.2)).trans (avg_pair g)

private theorem coeff_eq {I : Type*} [Fintype I] (j : Fintype (Cube I))
    (f : Cube I → ℝ) (s : Finset I) :
    fourierCoeff f s = @average _ j (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact avg_inst _ _ _

private def permCube {I K : Type*} (e : I ≃ K) : Cube K ≃ Cube I where
  toFun y := y ∘ e
  invFun y := y ∘ e.symm
  left_inv y := by funext i; simp [Function.comp]
  right_inv y := by funext i; simp [Function.comp]

private theorem char_map {I K : Type*} (e : I ≃ K) (s : Finset I) (x : Cube K) :
    character (s.map e.toEmbedding) x = character s (x ∘ e) := by
  simp [character, Function.comp]

theorem coeff_perm {I K : Type*} [Fintype I] [Fintype K] (e : I ≃ K)
    (f : Cube I → ℝ) (s : Finset K) :
    fourierCoeff (fun x => f (x ∘ e)) s =
      fourierCoeff f (s.map e.symm.toEmbedding) := by
  rw [coeff_eq (inferInstance : Fintype (Cube K)), coeff_eq (inferInstance : Fintype (Cube I))]
  let h := fun y : Cube I => f y * character (s.map e.symm.toEmbedding) y
  calc
    _ = average (fun x => h (permCube e x)) := by
          congr 1
          funext x
          dsimp only [h]
          rw [char_map]
          simp [permCube, Function.comp_def]
    _ = _ := avg_equiv (permCube e) h

private theorem coeff_zero {I : Type*} [Fintype I] (f : Cube I → ℝ) (s : Finset I)
    (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  by_contra hn
  exact (not_le_of_gt h) (Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))

theorem degree_perm_le {I K : Type*} [Fintype I] [Fintype K] (e : I ≃ K)
    (f : Cube I → ℝ) : fourierDegree (fun x => f (x ∘ e)) ≤ fourierDegree f := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [coeff_perm] at hn
  by_contra! h
  exact hn (coeff_zero _ _ (by simpa using h))

theorem sum_perm {I K : Type*} [Fintype I] [Fintype K] (e : I ≃ K)
    (f : Cube I → ℝ) : singletonSum (fun x => f (x ∘ e)) = singletonSum f := by
  unfold singletonSum
  simp_rw [coeff_perm, Finset.map_singleton]
  exact e.symm.sum_comp (fun j => fourierCoeff f {j})

def route {I J : Type*} (f : Cube I → ℝ) (p : Cube J → Equiv.Perm I)
    (x : Cube (I ⊕ J)) : ℝ := f ((x ∘ Sum.inl) ∘ p (x ∘ Sum.inr))

theorem route_coeff {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) (s : Finset I) (t : Finset J) :
    fourierCoeff (route f p) (s.disjSum t) =
      average (fun u => fourierCoeff f (s.map (p u).symm.toEmbedding) * character t u) := by
  let g := fun (y : Cube I) (u : Cube J) => (f (y ∘ p u) * character s y) * character t u
  calc
    _ = average (fun x : Cube (I ⊕ J) => g (x ∘ Sum.inl) (x ∘ Sum.inr)) := by
      rw [coeff_eq (inferInstance : Fintype (Cube (I ⊕ J)))]
      congr 1
      funext x
      simp only [g, route, character, Finset.prod_disjSum, Function.comp_apply, mul_assoc]
    _ = _ := (avg_split g).trans (by
      congr 1
      funext u
      rw [← coeff_perm (p u) f s, coeff_eq (inferInstance : Fintype (Cube I))]
      simp only [g, average, Finset.sum_mul, mul_assoc])

theorem route_data {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) (i : I) :
    fourierCoeff (route f p) {Sum.inl i} =
      average (fun u => fourierCoeff f {(p u).symm i}) := by
  have hs : ({i} : Finset I).disjSum (∅ : Finset J) = {Sum.inl i} := by
    ext a; cases a <;> simp
  rw [← hs, route_coeff]
  simp [character]

private theorem route_flat_data {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I)
    (hu : ∀ (i : I) (j : Fintype (Cube J)) (g : I → ℝ),
      @average _ j (fun u => g ((p u).symm i)) = average g) (i : I) :
    fourierCoeff (route f p) {Sum.inl i} = (Fintype.card I : ℝ)⁻¹ * singletonSum f := by
  calc
    _ = average (fun u => fourierCoeff f {(p u).symm i}) := route_data f p i
    _ = average (fun k : I => fourierCoeff f {k}) := hu i _ (fun k => fourierCoeff f {k})
    _ = _ := rfl

theorem route_degree {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) :
    fourierDegree (route f p) ≤ fourierDegree f + Fintype.card J := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  by_contra! h
  have hcard := Finset.card_disjSum s.toLeft s.toRight
  rw [Finset.toLeft_disjSum_toRight] at hcard
  have hb := Finset.card_le_univ s.toRight
  have hl : fourierDegree f < s.toLeft.card := by omega
  apply hn
  rw [← Finset.toLeft_disjSum_toRight (u := s), route_coeff]
  have hz (u : Cube J) : fourierCoeff f (s.toLeft.map (p u).symm.toEmbedding) = 0 :=
    coeff_zero _ _ (by simpa using hl)
  simp [hz, average]

def shift {M : Type*} (v : Cube M) : Equiv.Perm (Cube M) where
  toFun i a := Bool.xor (i a) (v a)
  invFun i a := Bool.xor (i a) (v a)
  left_inv i := by funext a; dsimp; cases i a <;> cases v a <;> rfl
  right_inv i := by funext a; dsimp; cases i a <;> cases v a <;> rfl

def delta {M : Type*} (u : Cube (Option M)) : Cube M :=
  fun a => Bool.xor (u (some a)) (u none)

def gadget {M : Type*} (f : Cube (Cube M) → ℝ) :=
  route f (fun u => shift (delta u))

private def addrEquiv {M : Type*} (i : Cube M) : Cube (Option M) ≃ Cube M × Bool where
  toFun u := ((shift (delta u)).symm i, u none)
  invFun z := fun a => match a with
    | none => z.2
    | some b => Bool.xor (Bool.xor (i b) (z.1 b)) z.2
  left_inv u := by
    funext a
    cases a with
    | none => rfl
    | some b =>
      change Bool.xor (Bool.xor (i b) (Bool.xor (i b) (Bool.xor (u (some b)) (u none)))) (u none) = _
      cases i b <;> cases u (some b) <;> cases u none <;> rfl
  right_inv z := by
    refine Prod.ext ?_ ?_
    · funext b
      change Bool.xor (i b) (Bool.xor (Bool.xor (Bool.xor (i b) (z.1 b)) z.2) z.2) = z.1 b
      cases i b <;> cases z.1 b <;> cases z.2 <;> rfl
    · rfl

private theorem addr_average {M : Type*} [Fintype M] (i : Cube M) (g : Cube M → ℝ) :
    average (fun u : Cube (Option M) => g ((shift (delta u)).symm i)) = average g := by
  calc
    _ = average (fun z : Cube M × Bool => g z.1) :=
      avg_equiv (addrEquiv i) (fun z : Cube M × Bool => g z.1)
    _ = average (fun _ : Bool => average g) := avg_pair (fun j (_ : Bool) => g j)
    _ = _ := avg_const (average g)

private theorem addr_average_any {M : Type*} [Fintype M] (i : Cube M)
    (j : Fintype (Cube (Option M))) (k : Fintype (Cube M)) (g : Cube M → ℝ) :
    @average _ j (fun u => g ((shift (delta u)).symm i)) = @average _ k g := by
  calc
    _ = average (fun u : Cube (Option M) => g ((shift (delta u)).symm i)) := avg_inst _ _ _
    _ = average g := addr_average i g
    _ = _ := avg_inst _ _ _

set_option maxHeartbeats 2000000 in
theorem gadget_data {M : Type*} [Fintype M] (f : Cube (Cube M) → ℝ) (i : Cube M) :
    fourierCoeff (gadget f) {Sum.inl i} =
      (Fintype.card (Cube M) : ℝ)⁻¹ * singletonSum f := by
  unfold gadget
  exact route_flat_data (I := Cube M) (J := Option M) f (fun u => shift (delta u))
    (fun k j g => addr_average_any k j (inferInstance : Fintype (Cube M)) g) i

theorem gadget_degree {M : Type*} [Fintype M] (f : Cube (Cube M) → ℝ) :
    fourierDegree (gadget f) ≤ fourierDegree f + Fintype.card M + 1 := by
  simpa [gadget, Nat.add_assoc] using route_degree f (fun u => shift (delta u))

private theorem sign_not (b : Bool) : sign (!b) = - sign b := by cases b <;> simp [sign]

private def flipAt {J : Type*} (j : J) : Equiv.Perm (Cube J) where
  toFun u k := if k = j then !(u k) else u k
  invFun u k := if k = j then !(u k) else u k
  left_inv u := by funext k; by_cases h : k = j <;> simp [h]
  right_inv u := by funext k; by_cases h : k = j <;> simp [h]

private theorem avg_char_zero {J : Type*} [Fintype J] (t : Finset J) (ht : t.Nonempty)
    (a : ℝ) : average (fun u => a * character t u) = 0 := by
  obtain ⟨j, hj⟩ := ht
  have hprod (u : Cube J) :
      character t u = sign (u j) * ∏ k ∈ t.erase j, sign (u k) := by
    calc
      _ = character (insert j (t.erase j)) u := by rw [Finset.insert_erase hj]
      _ = _ := by
        unfold character
        rw [Finset.prod_insert (by simp : j ∉ t.erase j)]
  have hc (u : Cube J) : character t (flipAt j u) = -character t u := by
    have hp : (∏ k ∈ t.erase j, sign (flipAt j u k)) = ∏ k ∈ t.erase j, sign (u k) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [flipAt, (Finset.mem_erase.mp hk).1]
    rw [hprod (flipAt j u), hprod u, hp]
    simp [flipAt, sign_not]
  let g := fun u : Cube J => a * character t u
  have hh := avg_equiv (flipAt j) g
  have hn : (fun u => g (flipAt j u)) = fun u => -g u := by
    funext u
    simp [g, hc]
  rw [hn] at hh
  change average g = 0
  simp only [average, Finset.sum_neg_distrib, mul_neg] at hh ⊢
  linarith only [hh]

theorem route_address {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) (j : J) : fourierCoeff (route f p) {Sum.inr j} = 0 := by
  have hs : (∅ : Finset I).disjSum {j} = {Sum.inr j} := by ext a; cases a <;> simp
  rw [← hs, route_coeff]
  simp only [Finset.map_empty]
  exact avg_char_zero {j} (Finset.singleton_nonempty j) _

theorem gadget_sum {M : Type*} [Fintype M] (f : Cube (Cube M) → ℝ) :
    singletonSum (gadget f) = singletonSum f := by
  unfold singletonSum
  rw [Fintype.sum_sum_type]
  simp_rw [gadget_data, show ∀ j : Option M, fourierCoeff (gadget f) {Sum.inr j} = 0 from
    route_address _ _]
  have hn : (Fintype.card (Cube M) : ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul, ← mul_assoc, hn, singletonSum]

def Antipodal {I : Type*} (f : Cube I → ℝ) := ∀ x, f (fun i => !(x i)) = - f x

theorem gadget_boolean {M : Type*} {f : Cube (Cube M) → ℝ} (hf : IsBoolean f) :
    IsBoolean (gadget f) := fun _ => hf _

private theorem delta_not {M : Type*} (u : Cube (Option M)) :
    delta (fun j => !(u j)) = delta u := by
  funext a
  change Bool.xor (!(u (some a))) (!(u none)) = Bool.xor (u (some a)) (u none)
  cases u (some a) <;> cases u none <;> rfl

theorem gadget_antipodal {M : Type*} {f : Cube (Cube M) → ℝ} (hf : Antipodal f) :
    Antipodal (gadget f) := by
  intro x
  let u : Cube (Option M) := x ∘ Sum.inr
  change f (fun i => !(x (.inl (shift (delta (fun j => !(u j))) i)))) =
    - f (fun i => x (.inl (shift (delta u) i)))
  rw [delta_not u]
  exact hf _

def toggle {M : Type*} (b : Cube M) (u : Cube (Option M)) : Cube (Option M)
  | none => u none
  | some a => u (some a) ^^ b a

def move {M : Type*} (b : Cube M) (x : Cube (Cube M ⊕ Option M)) :
    Cube (Cube M ⊕ Option M) :=
  Sum.elim (fun i => x (.inl (shift b i))) (toggle b (x ∘ Sum.inr))

theorem move_twice {M : Type*} (b : Cube M) (x : Cube (Cube M ⊕ Option M)) :
    move b (move b x) = x := by
  funext a
  cases a with
  | inl i =>
    change x (.inl (shift b (shift b i))) = x (.inl i)
    rw [show shift b (shift b i) = i from (shift b).left_inv i]
  | inr j =>
    cases j with
    | none => rfl
    | some a =>
      change ((x (.inr (some a)) ^^ b a) ^^ b a) = x (.inr (some a))
      cases x (Sum.inr (some a)) <;> cases b a <;> rfl

theorem move_preserves {M : Type*} (f : Cube (Cube M) → ℝ) (b : Cube M)
    (x : Cube (Cube M ⊕ Option M)) : gadget f (move b x) = gadget f x := by
  apply congrArg f
  funext i
  apply congrArg (fun j => x (Sum.inl j))
  funext a
  change ((i a ^^ ((x (.inr (some a)) ^^ b a) ^^ x (.inr none))) ^^ b a) =
    (i a ^^ (x (.inr (some a)) ^^ x (.inr none)))
  cases i a <;> cases x (Sum.inr (some a)) <;> cases b a <;> cases x (Sum.inr none) <;> rfl

theorem move_transitive {M : Type*} (i j : Cube M) :
    ∃ b : Cube M, ∀ x, move b x (.inl i) = x (.inl j) := by
  let b := fun a => i a ^^ j a
  refine ⟨b, fun x => ?_⟩
  have he : shift b i = j := by
    funext a
    change (i a ^^ (i a ^^ j a)) = j a
    cases i a <;> cases j a <;> rfl
  exact congrArg (fun k => x (Sum.inl k)) he

def pad {I J : Type*} (f : Cube I → ℝ) (x : Cube (I ⊕ J)) : ℝ := f (x ∘ Sum.inl)

theorem pad_coeff {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (s : Finset I) (t : Finset J) :
    fourierCoeff (pad f) (s.disjSum t) = if t = ∅ then fourierCoeff f s else 0 := by
  change fourierCoeff (route f (fun _ : Cube J => Equiv.refl I)) _ = _
  rw [route_coeff]
  have he : s.map (Equiv.refl I).symm.toEmbedding = s := by ext i; simp
  simp only [he]
  by_cases ht : t = ∅
  · subst t
    simp [character, avg_const]
  · rw [if_neg ht]
    exact avg_char_zero t (Finset.nonempty_iff_ne_empty.mpr ht) _

theorem pad_degree {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ) :
    fourierDegree (pad (J := J) f) ≤ fourierDegree f := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [← Finset.toLeft_disjSum_toRight (u := s), pad_coeff] at hn
  split_ifs at hn with ht
  · have hc := Finset.card_disjSum s.toLeft s.toRight
    rw [Finset.toLeft_disjSum_toRight, ht, Finset.card_empty, Nat.add_zero] at hc
    by_contra! h
    exact hn (coeff_zero _ _ (by omega))
  · exact (hn rfl).elim

theorem pad_sum {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ) :
    singletonSum (pad (J := J) f) = singletonSum f := by
  have hd (i : I) : fourierCoeff (pad (J := J) f) {Sum.inl i} = fourierCoeff f {i} := by
    change fourierCoeff (route f (fun _ : Cube J => Equiv.refl I)) _ = _
    rw [route_data]
    exact avg_const _
  have ha (j : J) : fourierCoeff (pad (J := J) f) {Sum.inr j} = 0 :=
    route_address f (fun _ : Cube J => Equiv.refl I) j
  unfold singletonSum
  rw [Fintype.sum_sum_type]
  simp [hd, ha]

theorem round_to_cube {M I : Type*} [Fintype M] [Fintype I]
    (hsize : Fintype.card I ≤ Fintype.card (Cube M))
    (f : Cube I → ℝ) (hB : IsBoolean f) (hA : Antipodal f) :
    ∃ g : Cube (Cube M) → ℝ, IsBoolean (gadget g) ∧ Antipodal (gadget g) ∧
      singletonSum (gadget g) = singletonSum f ∧
      fourierDegree (gadget g) ≤ fourierDegree f + Fintype.card M + 1 := by
  let J := Fin (Fintype.card (Cube M) - Fintype.card I)
  have hc : Fintype.card (I ⊕ J) = Fintype.card (Cube M) := by
    simp only [Fintype.card_sum, J, Fintype.card_fin]
    omega
  let e : I ⊕ J ≃ Cube M := Fintype.equivOfCardEq hc
  let q : Cube (I ⊕ J) → ℝ := pad f
  let g : Cube (Cube M) → ℝ := fun x => q (x ∘ e)
  have hBg : IsBoolean g := fun x => hB (fun i => x (e (.inl i)))
  have hAg : Antipodal g := fun x => hA (fun i => x (e (.inl i)))
  refine ⟨g, gadget_boolean hBg, gadget_antipodal hAg, ?_, ?_⟩
  · exact (gadget_sum g).trans ((sum_perm e q).trans (pad_sum (J := J) f))
  · have hd : fourierDegree g ≤ fourierDegree f :=
      (degree_perm_le e q).trans (pad_degree (J := J) f)
    exact (gadget_degree g).trans (Nat.add_le_add_right (Nat.add_le_add_right hd _) _)

end
end OrbitReduction



end Problem
