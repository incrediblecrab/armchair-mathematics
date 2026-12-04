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

-- from e06/library/l00
namespace SixPacking

private def mergeAway {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (x : α) : {y : α // y ≠ a} :=
  if hx : x = a then ⟨b, hab.symm⟩ else ⟨x, hx⟩

private theorem mergeAway_injOn {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (s : Finset α) (hs : ¬ (a ∈ s ∧ b ∈ s)) :
    Set.InjOn (mergeAway a b hab) (↑s : Set α) := by
  intro u hu v hv he
  have hval := congrArg Subtype.val he
  by_cases h : u = a <;> by_cases k : v = a
  · exact h.trans k.symm
  · have hb : b = v := by simpa [mergeAway, h, k] using hval
    exact (hs ⟨h ▸ hu, hb.symm ▸ hv⟩).elim
  · have hb : u = b := by simpa [mergeAway, h, k] using hval
    exact (hs ⟨k ▸ hv, hb ▸ hu⟩).elim
  · simpa [mergeAway, h, k] using hval

theorem compress31 {α : Type*} [Fintype α] (A : Fin 32 → Finset α)
    (hA : ∀ i, (A i).card = 6) :
    ∃ c : α → Fin 31, ∀ i, Set.InjOn c (↑(A i) : Set α) := by
  classical
  let Good (n : ℕ) := ∃ c : α → Fin n, ∀ i, Set.InjOn c (↑(A i) : Set α)
  have hex : ∃ n, Good n :=
    ⟨Fintype.card α, Fintype.equivFin α, fun _ => (Fintype.equivFin α).injective.injOn⟩
  let k := Nat.find hex
  obtain ⟨c, hc⟩ : Good k := Nat.find_spec hex
  let T (i : Fin 32) := (A i).image c
  have hT (i : Fin 32) : (T i).card = 6 :=
    (Finset.card_image_iff.mpr (hc i)).trans (hA i)
  have pair (a b : Fin k) (hab : a ≠ b) : ∃ i, a ∈ T i ∧ b ∈ T i := by
    by_contra hn
    let D := {j : Fin k // j ≠ a}
    let e := Fintype.equivFin D
    have hg : Good (Fintype.card D) := by
      refine ⟨fun x => e (mergeAway a b hab (c x)), ?_⟩
      intro i x hx y hy he
      apply hc i hx hy
      exact mergeAway_injOn a b hab (T i) (fun hi => hn ⟨i, hi⟩)
        (Finset.mem_image_of_mem c hx) (Finset.mem_image_of_mem c hy) (e.injective he)
    have hlt : Fintype.card D < k := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_subtype_lt (α := Fin k) (p := fun j => j ≠ a) (x := a) (by simp))
    exact (Nat.not_le_of_lt hlt) (Nat.find_min' hex hg)
  let U := (Finset.univ : Finset (Fin k)).powersetCard 2
  have hs : U ⊆ Finset.univ.biUnion (fun i => (T i).powersetCard 2) := by
    intro p hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    obtain ⟨i, ha, hb⟩ := pair a b hab
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, by simp [hab]⟩⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have he := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hcount : k.choose 2 ≤ 32 * Nat.choose 6 2 := by
    simpa [U, Finset.card_powersetCard, hT] using he
  have hk : k ≤ 31 := by
    by_contra! h
    have hm : Nat.choose 32 2 ≤ k.choose 2 := Nat.choose_le_choose 2 h
    exact (by decide : ¬ Nat.choose 32 2 ≤ 32 * Nat.choose 6 2) (hm.trans hcount)
  exact ⟨fun x => Fin.castLE hk (c x), fun i _ hx _ hy heq =>
    hc i hx hy (Fin.castLE_injective hk heq)⟩

private def layer (A N : Finset (Fin 31)) : Finset (Finset (Fin 31)) :=
  (Aᶜ.powersetCard (7 - N.card)).image (fun s => N ∪ s)

private theorem outside {A N s : Finset (Fin 31)} {k : ℕ} (hN : N ⊆ A)
    (hs : s ∈ Aᶜ.powersetCard k) : Disjoint N s := by
  apply Finset.disjoint_left.mpr
  intro z hz hzs
  exact (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hs).1 hzs)) (hN hz)

private theorem layer_card {A N : Finset (Fin 31)} (hA : A.card = 6) (hN : N ⊆ A) :
    (layer A N).card = Nat.choose 25 (7 - N.card) := by
  calc
    _ = (Aᶜ.powersetCard (7 - N.card)).card := by
      apply Finset.card_image_iff.mpr
      intro s hs t ht he
      ext z
      by_cases hz : z ∈ N
      · exact iff_of_false (Finset.disjoint_left.mp (outside hN hs) hz)
          (Finset.disjoint_left.mp (outside hN ht) hz)
      · have he' := congrArg (fun q : Finset (Fin 31) => z ∈ q) he
        simpa [hz] using (Iff.of_eq he')
    _ = _ := by simp [Finset.card_powersetCard, Finset.card_compl, hA]

private theorem layer_spec {A N q : Finset (Fin 31)} (hA : A.card = 6) (hN : N ⊆ A)
    (hq : q ∈ layer A N) : q.card = 7 ∧ ∀ z ∈ A, z ∈ q ↔ z ∈ N := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
  have he := Finset.mem_powersetCard.mp hs
  constructor
  · rw [Finset.card_union_of_disjoint (outside hN hs), he.2]
    have hn := Finset.card_le_card hN
    omega
  · intro z hz
    have hzs : z ∉ s := fun h => (Finset.mem_compl.mp (he.1 h)) hz
    simp [hzs]

private theorem layer_minorant (b : ℕ) (hb : b ≤ 6) :
    301070 ≤ Nat.choose 25 (7 - b) + 123970 * b := by
  interval_cases b <;> decide +kernel

theorem negative_budget {α : Type*} [Fintype α] (A N : Fin 32 → Finset α)
    (hA : ∀ i, (A i).card = 6) (hN : ∀ i, N i ⊆ A i)
    (hconf : ∀ i j, i ≠ j → ∃ x ∈ A i, x ∈ A j ∧ ¬(x ∈ N i ↔ x ∈ N j)) :
    57 ≤ ∑ i, (N i).card := by
  classical
  obtain ⟨c, hc⟩ := compress31 A hA
  let W (i : Fin 32) := (A i).image c
  let D (i : Fin 32) := (N i).image c
  have hw (i) : (W i).card = 6 := (Finset.card_image_iff.mpr (hc i)).trans (hA i)
  have hd (i) : D i ⊆ W i := Finset.image_subset_image (hN i)
  have hdc (i) : (D i).card = (N i).card :=
    Finset.card_image_iff.mpr (fun _ hx _ hy he => hc i (hN i hx) (hN i hy) he)
  have him {i : Fin 32} {x : α} (hx : x ∈ A i) : c x ∈ D i ↔ x ∈ N i := by
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact (hc i (hN i hy) hx he) ▸ hy
    · exact Finset.mem_image_of_mem c
  have dis : (↑(Finset.univ : Finset (Fin 32)) : Set (Fin 32)).PairwiseDisjoint
      (fun i => layer (W i) (D i)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro q hi hj
    obtain ⟨x, hxi, hxj, hn⟩ := hconf i j hij
    have li := (layer_spec (hw i) (hd i) hi).2 (c x) (Finset.mem_image_of_mem c hxi)
    have lj := (layer_spec (hw j) (hd j) hj).2 (c x) (Finset.mem_image_of_mem c hxj)
    exact hn ((him hxi).symm.trans (li.symm.trans (lj.trans (him hxj))))
  have hcap : (∑ i, Nat.choose 25 (7 - (N i).card)) ≤ 2629575 := calc
    _ = ∑ i, (layer (W i) (D i)).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [layer_card (hw i) (hd i), hdc]
    _ = (Finset.univ.biUnion (fun i => layer (W i) (D i))).card :=
      (Finset.card_biUnion dis).symm
    _ ≤ ((Finset.univ : Finset (Fin 31)).powersetCard 7).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (layer_spec (hw i) (hd i) hi).1⟩
    _ = 2629575 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide +kernel
  have low := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 32) _ =>
    layer_minorant (N i).card ((Finset.card_le_card (hN i)).trans_eq (hA i)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at low
  omega

end SixPacking

namespace GraphShell

open Polynomial

def weight {ι : Type*} [Fintype ι] (x : Cube ι) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

noncomputable def enumerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) : Polynomial ℝ :=
  ∑ x, C (f x) * X ^ weight x

noncomputable def a : Polynomial ℝ := C (1 / 2 : ℝ) * (1 + X)
noncomputable def b : Polynomial ℝ := C (1 / 2 : ℝ) * (1 - X)

private theorem factor_bit (t : Bool) :
    C (sign t) * b + a = if t then (X : Polynomial ℝ) else 1 := by
  have hh : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : Polynomial ℝ) := by
    rw [← map_add]
    norm_num
  cases t <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true,
    map_one, map_neg, one_mul, neg_one_mul, a, b]
  · linear_combination hh
  · linear_combination (X : Polynomial ℝ) * hh

theorem point_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Cube ι) :
    (X : Polynomial ℝ) ^ weight x =
      ∑ s : Finset ι, C (character s x) * b ^ s.card * a ^ (Fintype.card ι - s.card) := by
  calc
    _ = ∏ i, (if x i then (X : Polynomial ℝ) else 1) := by
      rw [Finset.prod_ite]
      simp [weight]
    _ = ∏ i, (C (sign (x i)) * b + a) := by simp_rw [factor_bit]
    _ = _ := by
      rw [Finset.prod_add (fun i => C (sign (x i)) * b) (fun _ => a) Finset.univ,
        Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro s _
      simp [Finset.prod_mul_distrib, character, Finset.card_sdiff_of_subset]

theorem shell_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ) :
    enumerator f = ∑ s : Finset ι, C (∑ x, f x * character s x) *
      b ^ s.card * a ^ (Fintype.card ι - s.card) := by
  unfold enumerator
  simp_rw [point_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]

theorem shell_divisibility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {d : ℕ} (hd : fourierDegree f ≤ d) :
    (1 + X : Polynomial ℝ) ^ (Fintype.card ι - d) ∣ enumerator f := by
  rw [shell_expansion]
  apply Finset.dvd_sum
  intro s _
  by_cases hs : s.card ≤ d
  · have hp := pow_dvd_pow (1 + X : Polynomial ℝ)
        (show Fintype.card ι - d ≤ Fintype.card ι - s.card by omega)
    have ha : (1 + X : Polynomial ℝ) ^ (Fintype.card ι - s.card) ∣
        a ^ (Fintype.card ι - s.card) := by
      rw [a, mul_pow]
      exact dvd_mul_left _ _
    exact (hp.trans ha).trans (dvd_mul_left _ _)
  · have hz := raw_vanish_above_degree inferInstance f s (lt_of_le_of_lt hd (by omega))
    rw [hz, map_zero, zero_mul, zero_mul]
    exact dvd_zero _

private theorem coeff_sum' {α : Type*} (s : Finset α) (p : α → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

theorem coeff_enumerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (k : ℕ) :
    (enumerator f).coeff k = ∑ x : Cube ι, if weight x = k then f x else 0 := by
  simp only [enumerator, coeff_sum', coeff_C_mul, coeff_X_pow]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : weight x = k
  · simp [h]
  · simp [h, Ne.symm h]

private theorem weight_le {ι : Type*} [Fintype ι] (x : Cube ι) :
    weight x ≤ Fintype.card ι := by
  simpa only [weight, Finset.card_univ] using
    Finset.card_le_card (Finset.filter_subset (fun i => x i = true) Finset.univ)

theorem sum_shell {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1), w k * (enumerator f).coeff k) =
      ∑ x, w (weight x) * f x := by
  simp_rw [coeff_enumerator, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (weight x)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le x)))).elim

theorem shell_constraint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {d : ℕ} (hd : fourierDegree f ≤ d)
    (J : Finset ℕ) (w : ℕ → ℝ)
    (h : ∀ j ≤ d, j ≤ Fintype.card ι →
      ∑ k ∈ J, w k * (b ^ j * a ^ (Fintype.card ι - j)).coeff k = 0) :
    ∑ k ∈ J, w k * (enumerator f).coeff k = 0 := by
  rw [shell_expansion]
  simp only [mul_assoc, coeff_sum', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  let z : ℝ := ∑ x, f x * character s x
  let p := b ^ s.card * a ^ (Fintype.card ι - s.card)
  change ∑ k ∈ J, w k * (C z * p).coeff k = 0
  calc
    _ = z * ∑ k ∈ J, w k * p.coeff k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [coeff_C_mul]
      ring
    _ = 0 := by
      by_cases hs : s.card ≤ d
      · rw [show (∑ k ∈ J, w k * p.coeff k) = 0 from h _ hs (Finset.card_le_univ _),
          mul_zero]
      · have hz : z = 0 := raw_vanish_above_degree inferInstance f s (lt_of_le_of_lt hd (by omega))
        rw [hz, zero_mul]

private theorem bit_score {ι : Type*} [Fintype ι] (x : Cube ι) :
    (∑ i, sign (x i)) = (Fintype.card ι : ℝ) - 2 * weight x := by
  have hi (i : ι) : sign (x i) = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
    cases hx : x i <;> norm_num [sign, hx]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [weight, Finset.sum_boole]

theorem shell_objective {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ) :
    fourierCoeff f ∅ + singletonSum f = (Fintype.card (Cube ι) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ((Fintype.card ι : ℝ) + 1 - 2 * k) * (enumerator f).coeff k := by
  let K := (Fintype.card (Cube ι) : ℝ)⁻¹
  have hr (s : Finset ι) : fourierCoeff f s = K * ∑ x, f x * character s x := by
    unfold fourierCoeff
    exact congrArg (fun u : Fintype (Cube ι) =>
      @average _ u (fun x => f x * character s x)) (Subsingleton.elim _ _)
  have he : fourierCoeff f ∅ = K * ∑ x, f x := by simp [hr, character]
  have hl : singletonSum f = K * ∑ x, f x * ∑ i, sign (x i) := by
    simp only [singletonSum, hr, character, Finset.prod_singleton, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [he, hl, ← mul_add, ← Finset.sum_add_distrib,
    sum_shell f (fun k => (Fintype.card ι : ℝ) + 1 - 2 * k)]
  apply congrArg (fun v => K * v)
  apply Finset.sum_congr rfl
  intro x _
  rw [bit_score]
  ring

theorem dual_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {d : ℕ} (hd : fourierDegree f ≤ d)
    (w lo hi : ℕ → ℝ)
    (hl : ∀ k ≤ Fintype.card ι, lo k ≤ (enumerator f).coeff k)
    (hu : ∀ k ≤ Fintype.card ι, (enumerator f).coeff k ≤ hi k)
    (hc : ∀ j ≤ d, j ≤ Fintype.card ι →
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ((Fintype.card ι : ℝ) + 1 - 2 * k - w k) *
          (b ^ j * a ^ (Fintype.card ι - j)).coeff k = 0) :
    fourierCoeff f ∅ + singletonSum f ≤ (Fintype.card (Cube ι) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        max (w k * lo k) (w k * hi k) := by
  let m := Fintype.card ι
  have hz := shell_constraint f hd (Finset.range (m+1))
    (fun k => (m : ℝ) + 1 - 2 * k - w k) hc
  have he :
      (∑ k ∈ Finset.range (m+1), ((m : ℝ) + 1 - 2 * k) * (enumerator f).coeff k) =
        ∑ k ∈ Finset.range (m+1), w k * (enumerator f).coeff k := by
    apply sub_eq_zero.mp
    simpa only [sub_mul, Finset.sum_sub_distrib] using hz
  rw [shell_objective, he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hw : 0 ≤ w k
  · exact (mul_le_mul_of_nonneg_left (hu k hk') hw).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left (hl k hk') (le_of_not_ge hw)).trans (le_max_left _ _)

private def bitsEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset ι ≃ Cube ι where
  toFun s i := decide (i ∈ s)
  invFun x := Finset.univ.filter fun i => x i = true
  left_inv := by intro s; ext i; simp
  right_inv := by
    intro x
    funext i
    cases hx : x i <;> simp [hx]

theorem shell_size (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (∑ x : Cube ι, if weight x = k then (1 : ℝ) else 0) =
      ((Fintype.card ι).choose k : ℝ) := by
  have hw (s : Finset ι) : weight (bitsEquiv ι s) = s.card :=
    congrArg Finset.card ((bitsEquiv ι).left_inv s)
  have hf : (Finset.univ.filter fun s : Finset ι => s.card = k) =
      (Finset.univ : Finset ι).powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  calc
    _ = ∑ s : Finset ι, if weight (bitsEquiv ι s) = k then (1 : ℝ) else 0 :=
      ((bitsEquiv ι).sum_comp (fun x => if weight x = k then (1 : ℝ) else 0)).symm
    _ = _ := by
      simp only [hw, Finset.sum_boole, hf, Finset.card_powersetCard, Finset.card_univ]

theorem boolean_shell_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hb : IsBoolean f) (k : ℕ) :
    -((Fintype.card ι).choose k : ℝ) ≤ (enumerator f).coeff k ∧
      (enumerator f).coeff k ≤ ((Fintype.card ι).choose k : ℝ) := by
  rw [← shell_size ι k, coeff_enumerator, ← Finset.sum_neg_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro x _ <;>
    by_cases hw : weight x = k <;> rcases hb x with he | he <;> simp [hw, he]

end GraphShell



end Problem
