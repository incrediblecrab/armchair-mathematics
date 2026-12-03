import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


-- from e01/library/l00
theorem fork_gram_certificate (a b c u v w : ℝ)
    (ha : 32 ≤ a) (ha' : a ≤ (101 / 100 : ℝ)^2 * 32)
    (hb : 32 ≤ b) (hb' : b ≤ (101 / 100 : ℝ)^2 * 32)
    (hc : 9 ≤ c) (hc' : c ≤ (101 / 100 : ℝ)^2 * 9)
    (hu : 64 ≤ a + b - 2*u) (hu' : a + b - 2*u ≤ (101 / 100 : ℝ)^2 * 64)
    (hv : 9 ≤ a + c - 2*v) (hv' : a + c - 2*v ≤ (101 / 100 : ℝ)^2 * 9)
    (hw : 41 ≤ b + c - 2*w) (hw' : b + c - 2*w ≤ (101 / 100 : ℝ)^2 * 41) :
    |u| < 1 ∧ |w| < 1 ∧ |v| < 33/2 ∧
      623/4 ≤ a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2 := by
  have U : |u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have V : |v| < 33/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have W : |w| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨U, W, V, ?_⟩
  have term {x q s t : ℝ} (hx : x ≤ s) (hs : 0 ≤ s) (hq : |q| ≤ t) :
      x*q^2 ≤ s*t^2 := by
    apply mul_le_mul hx _ (sq_nonneg q) hs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) hq 2
  have A := term (show a ≤ 33 by linarith) (by norm_num) W.le
  have B := term (show b ≤ 33 by linarith) (by norm_num) V.le
  have C := term (show c ≤ 10 by linarith) (by norm_num) U.le
  have M : |u*v*w| ≤ 1*(33/2)*1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul U.le V.le (abs_nonneg v) (by norm_num))
      W.le (abs_nonneg w) (by norm_num)
  have L : (32:ℝ)*32*9 ≤ a*b*c :=
    mul_le_mul (mul_le_mul ha hb (by norm_num) (by linarith)) hc
      (by norm_num) (mul_nonneg (by linarith) (by linarith))
  nlinarith only [A, B, C, M, L, neg_abs_le (u*v*w)]

-- from e01/library/l01
def forkAmp (q : Fin 4) (h s : ℝ) : ℝ :=
  if q.val = 1 then s else if q.val = 2 then h - s else 0

theorem fork_margin_contract (q : Fin 4) (h s : ℝ) (hs : 0 ≤ s) (ht : s ≤ h) :
    2 * forkAmp q h s + min s (h - s) ≤
      min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
  have aux (m : ℝ) (L : m ≤ s) (R : m ≤ h - s) :
      2 * forkAmp q h s + m ≤
        min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
    apply le_min <;> fin_cases q <;> norm_num [forkAmp] <;> linarith only [L, R, hs, ht]
  exact aux _ (min_le_left ..) (min_le_right ..)

theorem fork_separate_signs (q : Fin 4) (h s t : ℝ)
    (hq : q.val = 1 ∨ q.val = 2) :
    min s (h-s) + min t (h-t) ≤ forkAmp q h s + forkAmp q h t := by
  rcases hq with hi | hi
  · simpa [forkAmp, hi] using add_le_add (min_le_left s (h-s)) (min_le_left t (h-t))
  · simpa [forkAmp, hi] using add_le_add (min_le_right s (h-s)) (min_le_right t (h-t))

-- from e01/library/l02
theorem fork_tail_telescope (A m : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, 2 * A i + m (i+1) ≤ m i) :
    2 * (∑ i ∈ Finset.range n, A i) + m n ≤ m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have last := step n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

-- from e01/library/l03
theorem fork_separate_quarters (i j : Fin 4) (h s t : ℝ) (hh : 0 ≤ h)
    (hij : i.val < j.val) :
    min s (h-s) + min t (h-t) ≤
      ((j.val : ℝ)*h+t) - ((i.val : ℝ)*h+s) := by
  have hidx : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have gap := mul_le_mul_of_nonneg_right hidx hh
  linarith [min_le_right s (h-s), min_le_left t (h-t)]

-- from e01/library/l04
theorem fork_fold_pythagoras (u v r t z : ℝ) (hu : u^2 + v^2 = 1) :
    (r*t*u-z*v)^2 + (r*t*v+z*u)^2 = (r*t)^2+z^2 := by
  linear_combination ((r*t)^2+z^2) * hu

-- from e01/library/l05
theorem fork_perturb_half {X : Type*} [PseudoMetricSpace X] (x y p q : X)
    (ht : dist x p + dist y q ≤ dist p q / 2) :
    dist p q / 2 ≤ dist x y ∧ dist x y ≤ 3 * dist p q / 2 := by
  have a := dist_triangle p x q
  have b := dist_triangle x y q
  have c := dist_triangle x p y
  have d := dist_triangle p q y
  rw [dist_comm p x] at a
  rw [dist_comm q y] at d
  constructor <;> linarith

theorem fork_fold_comparison {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x₁ x₂ p₁ p₂ : X) (y₁ y₂ q₁ q₂ : Y)
    (heq : dist p₁ p₂ = dist q₁ q₂)
    (hx : dist x₁ p₁ + dist x₂ p₂ ≤ dist p₁ p₂ / 2)
    (hy : dist y₁ q₁ + dist y₂ q₂ ≤ dist q₁ q₂ / 2) :
    dist x₁ x₂ / 3 ≤ dist y₁ y₂ ∧ dist y₁ y₂ ≤ 3 * dist x₁ x₂ := by
  obtain ⟨L, U⟩ := fork_perturb_half _ _ _ _ hx
  obtain ⟨L', U'⟩ := fork_perturb_half _ _ _ _ hy
  constructor <;> linarith

namespace ClusterLayers

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

structure Split (S : Finset X) (D : ℝ) (E : Type*) [NormedAddCommGroup E] where
  cell : X → Finset X
  rep : X → X
  chart : X → E
  sub : ∀ x ∈ S, cell x ⊆ S
  proper : ∀ x ∈ S, cell x ≠ S
  own : ∀ x ∈ S, x ∈ cell x
  mark : ∀ x ∈ S, rep x ∈ cell x
  same : ∀ x ∈ S, ∀ y ∈ S, cell x = cell y → rep x = rep y
  spread : ∀ x ∈ S, ∀ y ∈ S, cell x ≠ cell y →
    ∀ u ∈ cell x, ∀ v ∈ cell x, 4 * dist u v ≤ dist (rep x) (rep y)
  chart_bounds : ∀ x ∈ S, ∀ y ∈ S,
    dist (rep x) (rep y) ≤ dist (chart (rep x)) (chart (rep y)) ∧
    dist (chart (rep x)) (chart (rep y)) ≤ D * dist (rep x) (rep y)

structure Bounds (S : Finset X) (D : ℝ) (f : ℕ → X → E) : Prop where
  size : ∀ x ∈ S, ∀ L : ℝ, (∀ u ∈ S, ∀ v ∈ S, dist u v ≤ L) →
    ∀ j, ‖f j x‖ ≤ D * L * (1/4 : ℝ)^j
  first_split : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃ t < S.card, ∃ R : ℝ,
      R/2 ≤ dist x y ∧ dist x y ≤ 3*R/2 ∧
      (∀ i < t, f i x = f i y) ∧
      R ≤ dist (f t x) (f t y) ∧ dist (f t x) (f t y) ≤ D*R ∧
      ∀ j : ℕ, dist (f (t+1+j) x) (f (t+1+j) y) ≤
        2*D*R*(1/4 : ℝ)^(j+1)

theorem build {Ω : Finset X} {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ A : Finset X, A ⊆ Ω → 1 < A.card → Nonempty (Split A D E)) :
    ∃ f : ℕ → X → E, Bounds Ω D f := by
  classical
  suffices all : ∀ n : ℕ, ∀ S : Finset X, S.card = n → S ⊆ Ω →
      ∃ f : ℕ → X → E, Bounds S D f by
    exact all _ Ω rfl le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hS
    by_cases large : 1 < S.card
    · obtain ⟨p⟩ := hs S hS large
      obtain ⟨o, ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have recData (C : Finset X) : ∃ f : ℕ → X → E,
          (C.card < n ∧ C ⊆ Ω) → Bounds C D f := by
        by_cases H : C.card < n ∧ C ⊆ Ω
        · obtain ⟨f, hf⟩ := ih C.card H.1 C rfl H.2
          exact ⟨f, fun _ => hf⟩
        · exact ⟨fun _ _ => 0, fun h => (H h).elim⟩
      choose F hF using recData
      have smaller (x : X) (hx : x ∈ S) : (p.cell x).card < S.card :=
        Finset.card_lt_card (lt_of_le_of_ne (p.sub x hx) (p.proper x hx))
      have data (x : X) (hx : x ∈ S) : Bounds (p.cell x) D (F (p.cell x)) :=
        hF _ ⟨hn ▸ smaller x hx, fun _ h => hS (p.sub x hx h)⟩
      let f : ℕ → X → E := fun i x => match i with
        | 0 => p.chart (p.rep x) - p.chart (p.rep o)
        | j+1 => F (p.cell x) j x
      have cap (x : X) (hx : x ∈ S) (L : ℝ)
          (hL : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ L) :
          ∀ u ∈ p.cell x, ∀ v ∈ p.cell x, dist u v ≤ L/4 := by
        obtain ⟨y, hy, hout⟩ : ∃ y ∈ S, y ∉ p.cell x := by
          by_contra! he
          exact p.proper x hx (le_antisymm (p.sub x hx) (fun y hy => he y hy))
        have hne : p.cell x ≠ p.cell y := fun e => hout (e ▸ p.own y hy)
        intro u hu v hv
        linarith [p.spread x hx y hy hne u hu v hv,
          hL _ (p.sub x hx (p.mark x hx)) _ (p.sub y hy (p.mark y hy))]
      refine ⟨f, ⟨?_, ?_⟩⟩
      · intro x hx L hL j
        cases j with
        | zero =>
          simpa [f, ← dist_eq_norm] using
            ((p.chart_bounds x hx o ho).2.trans (mul_le_mul_of_nonneg_left
              (hL _ (p.sub x hx (p.mark x hx)) _ (p.sub o ho (p.mark o ho))) hD))
        | succ j =>
          calc
            ‖f (j+1) x‖ ≤ D * (L/4) * (1/4 : ℝ)^j :=
              (data x hx).size x (p.own x hx) _ (cap x hx L hL) j
            _ = _ := by rw [pow_succ]; ring
      · intro x hx y hy hxy
        by_cases he : p.cell x = p.cell y
        · have hyc : y ∈ p.cell x := he ▸ p.own y hy
          obtain ⟨t, ht, R, lo, up, eqs, a, b, tail⟩ :=
            (data x hx).first_split x (p.own x hx) y hyc hxy
          refine ⟨t+1, by have := smaller x hx; omega, R, lo, up, ?_, ?_, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => simp [f, p.same x hx y hy he]
            | succ i =>
              change F (p.cell x) i x = F (p.cell y) i y
              rw [← he]
              exact eqs i (by omega)
          · simpa only [f, ← he] using a
          · simpa only [f, ← he] using b
          · intro j
            have hi : t+1+1+j = (t+1+j)+1 := by omega
            rw [hi]
            simpa only [f, ← he] using tail j
        · let R := dist (p.rep x) (p.rep y)
          have dx : ∀ u ∈ p.cell x, ∀ v ∈ p.cell x, dist u v ≤ R/4 := by
            intro u hu v hv
            dsimp [R]
            linarith [p.spread x hx y hy he u hu v hv]
          have dy : ∀ u ∈ p.cell y, ∀ v ∈ p.cell y, dist u v ≤ R/4 := by
            intro u hu v hv
            have h := p.spread y hy x hx (Ne.symm he) u hu v hv
            rw [dist_comm (p.rep y) (p.rep x)] at h
            dsimp [R]
            linarith
          have legs : dist x (p.rep x) + dist y (p.rep y) ≤ R/2 := by
            linarith [dx x (p.own x hx) _ (p.mark x hx), dy y (p.own y hy) _ (p.mark y hy)]
          obtain ⟨lo, up⟩ := fork_perturb_half x y (p.rep x) (p.rep y) legs
          refine ⟨0, by omega, R, lo, up, by simp, ?_, ?_, ?_⟩
          · simpa [f, R] using (p.chart_bounds x hx y hy).1
          · simpa [f, R] using (p.chart_bounds x hx y hy).2
          · intro j
            have hi : 0+1+j = j+1 := by omega
            rw [hi]
            have a := (data x hx).size x (p.own x hx) _ dx j
            have b := (data y hy).size y (p.own y hy) _ dy j
            calc
              dist (f (j+1) x) (f (j+1) y)
                  ≤ ‖F (p.cell x) j x‖ + ‖F (p.cell y) j y‖ := by
                      simpa [f] using dist_triangle (F (p.cell x) j x) 0 (F (p.cell y) j y)
              _ ≤ D*(R/4)*(1/4 : ℝ)^j + D*(R/4)*(1/4 : ℝ)^j := add_le_add a b
              _ = _ := by rw [pow_succ]; ring
    · refine ⟨fun _ _ => 0, ⟨?_, ?_⟩⟩
      · intro x hx L hL j
        have hL' : 0 ≤ L := by simpa using hL x hx x hx
        simpa only [norm_zero] using
          mul_nonneg (mul_nonneg hD hL') (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) j)
      · intro x hx y hy hxy
        exact (hxy (Finset.card_le_one.mp (by omega : S.card ≤ 1) x hx y hy)).elim

end ClusterLayers



end Problem
