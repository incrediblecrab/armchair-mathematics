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


theorem ann_insert_doubling {S : Set RealL2} {m : ℕ}
    (hS : DoublingAtMost S m) (p : S) (o : RealL2) {t : ℝ}
    (hb : ∀ y : S, dist (y : RealL2) (p : RealL2) ≤ t)
    (hfar : 3*t ≤ dist (p : RealL2) o) :
    DoublingAtMost (insert o S) (max m 2) := by
  classical
  let T : Set RealL2 := insert o S
  let c : T := ⟨o, Set.mem_insert _ _⟩
  let e : S ↪ T :=
    ⟨fun y => ⟨y.val, Set.mem_insert_of_mem _ y.property⟩, by
      intro a b hab
      exact Subtype.ext (congrArg (fun u : T => (u : RealL2)) hab)⟩
  have casesT (z : T) : z = c ∨ ∃ a : S, e a = z := by
    rcases Set.mem_insert_iff.mp z.property with hz | hz
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have far (a : S) : 2*t ≤ dist o (a : RealL2) := by
    have h := dist_triangle (p : RealL2) (a : RealL2) o
    rw [dist_comm (p : RealL2) (a : RealL2), dist_comm (a : RealL2) o] at h
    linarith [hb a]
  intro x r hr
  by_cases h : 2*t < r
  · refine ⟨{c, e p}, ?_, ?_⟩
    · calc
        ({c, e p} : Finset T).card ≤ 2 := by
          by_cases hc : c = e p <;> simp [hc]
        _ ≤ max m 2 := le_max_right _ _
    · intro y _
      rcases casesT y with rfl | ⟨a, rfl⟩
      · exact ⟨c, by simp, by rw [dist_self]; linarith⟩
      · refine ⟨e p, by simp, ?_⟩
        change dist (a : RealL2) (p : RealL2) < r/2
        linarith [hb a]
  · have hs : r ≤ 2*t := le_of_not_gt h
    rcases casesT x with rfl | ⟨a, rfl⟩
    · refine ⟨{c}, ?_, ?_⟩
      · simp only [Finset.card_singleton]
        exact le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
      · intro y hy
        refine ⟨c, by simp, ?_⟩
        rcases casesT y with rfl | ⟨b, rfl⟩
        · rw [dist_self]; linarith
        · change dist (b : RealL2) o < r at hy
          rw [dist_comm] at hy
          exfalso
          linarith [far b]
    · obtain ⟨C, hC, hcov⟩ := hS a r hr
      refine ⟨C.map e, ?_, ?_⟩
      · simpa only [Finset.card_map] using hC.trans (le_max_left m 2)
      · intro y hy
        rcases casesT y with rfl | ⟨b, rfl⟩
        · change dist o (a : RealL2) < r at hy
          exfalso
          linarith [far a]
        · obtain ⟨z, hz, hd⟩ := hcov b hy
          exact ⟨e z, Finset.mem_map.mpr ⟨z, hz, rfl⟩, hd⟩

theorem ann_entire_bounded_set_in_one_core {S : Set RealL2} {m : ℕ}
    (hS : DoublingAtMost S m) (p q : S) (hne : q ≠ p)
    (R : ℝ) (hb : ∀ y : S, dist (y : RealL2) (p : RealL2) ≤ R) :
    ∃ (j : ℤ) (o : RealL2), DoublingAtMost (insert o S) (max m 2) ∧
      ∀ y : S, 2*(2:ℝ)^j ≤ dist (y : RealL2) o ∧
        dist (y : RealL2) o ≤ 4*(2:ℝ)^j := by
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hpow (b : ℕ) : (b : ℝ) + 1 ≤ (2:ℝ)^b := by
    induction b with
    | zero => norm_num
    | succ b ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [show (0:ℝ) ≤ b by positivity]
  let t := (2:ℝ)^(n:ℤ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hR : R ≤ (2:ℝ)^n := by linarith [hpow n]
  have hRt : R ≤ t := by simpa [t] using hR
  have hb' (y : S) : dist (y : RealL2) (p : RealL2) ≤ t := (hb y).trans hRt
  let v : RealL2 := (q : RealL2) - (p : RealL2)
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let a := 3*t/‖v‖
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let o : RealL2 := (p : RealL2) + a • v
  have he : dist (p : RealL2) o = 3*t := by
    calc
      dist (p : RealL2) o = ‖((p : RealL2) + a • v) - (p : RealL2)‖ := by
        rw [dist_comm, dist_eq_norm]
      _ = ‖a • v‖ := by congr 1; abel
      _ = 3*t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
        exact div_mul_cancel₀ _ hvpos.ne'
  refine ⟨(n : ℤ), o, ann_insert_doubling hS p o hb' he.ge, ?_⟩
  intro y
  have h₁ := dist_triangle (p : RealL2) (y : RealL2) o
  rw [dist_comm (p : RealL2) (y : RealL2), he] at h₁
  have h₂ := dist_triangle (y : RealL2) (p : RealL2) o
  rw [he] at h₂
  change 2*t ≤ dist (y : RealL2) o ∧ dist (y : RealL2) o ≤ 4*t
  constructor <;> linarith [hb' y]



end Problem
