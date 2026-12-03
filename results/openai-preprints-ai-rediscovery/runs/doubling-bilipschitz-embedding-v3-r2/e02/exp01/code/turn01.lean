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


-- from e01/library/l01
theorem loop_tail_budget (a b : ℕ → ℝ) (n : ℕ) :
    (∀ i < n, 2 * a i + b (i + 1) ≤ b i) →
    2 * (∑ i ∈ Finset.range n, a i) + b n ≤ b 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have prev := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have last := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

-- from e01/library/l02
theorem loop_first_split_budget (h u v t s z w : ℝ)
    (split : u + h ≤ v ∨ (u = v ∧
      ((t - u) + (s - u) ≤ |w - z| ∨
       (u + h - t) + (u + h - s) ≤ |w - z|))) :
    min (t - u) (u + h - t) + min (s - v) (v + h - s) ≤
      max |s - t| |w - z| := by
  rcases split with gap | ⟨huv, hs⟩
  · calc
      _ ≤ (u + h - t) + (s - v) :=
        add_le_add (min_le_right _ _) (min_le_left _ _)
      _ ≤ s - t := by linarith
      _ ≤ |s - t| := le_abs_self _
      _ ≤ _ := le_max_left _ _
  · subst v
    refine le_trans ?_ (le_max_right _ _)
    rcases hs with hs | hs
    · exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hs
    · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans hs

-- from e01/library/l03
theorem loop_planar_comparison {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (v e : E) (w z : F) (hv : ‖w‖ = ‖v‖)
    (horth : ‖v + e‖ ^ 2 = ‖v‖ ^ 2 + ‖e‖ ^ 2)
    (he : 2 * ‖e‖ ≤ ‖v‖) (hz : 2 * ‖z‖ ≤ ‖w‖) :
    ‖v + e‖ ^ 2 ≤ 5 * ‖w + z‖ ^ 2 ∧
      4 * ‖w + z‖ ^ 2 ≤ 9 * ‖v + e‖ ^ 2 := by
  have lower : ‖w‖ ≤ ‖w + z‖ + ‖z‖ := by
    simpa using norm_sub_le (w + z) z
  have upper := norm_add_le w z
  have hlow : ‖v‖ ≤ 2 * ‖w + z‖ := by linarith only [hv, hz, lower]
  have hupp : 2 * ‖w + z‖ ≤ 3 * ‖v‖ := by linarith only [hv, hz, upper]
  have he2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖e‖) he
  have hl2 := mul_self_le_mul_self (norm_nonneg v) hlow
  have hu2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖w + z‖) hupp
  constructor
  · nlinarith only [horth, he2, hl2]
  · nlinarith only [horth, hu2, sq_nonneg ‖e‖]

namespace ClusterGluing

def carrier (C : ℕ → Set RealL2) : Set RealL2 :=
  {z | z = 0 ∨ ∃ i, z ∈ C i}

theorem doubling_carrier (C : ℕ → Set RealL2) (a : ℕ → RealL2)
    (t : ℕ → ℝ) (b : ℕ) (ht : ∀ i, 0 < t i)
    (hsep : ∀ i j, i < j → t j ≤ t i / 16)
    (ha : ∀ i, a i ∈ C i) (hrad : ∀ i, dist (a i) 0 = t i)
    (hsmall : ∀ i z, z ∈ C i → dist z (a i) ≤ t i / 16)
    (hd : ∀ i, DoublingAtMost (C i) b) :
    DoublingAtMost (carrier C) (max b 2) := by
  classical
  intro x r hr
  let o : carrier C := ⟨0, Or.inl rfl⟩
  let inc (i : ℕ) (z : C i) : carrier C := ⟨z.val, Or.inr ⟨i, z.property⟩⟩
  let meets (i : ℕ) : Prop :=
    ∃ z : carrier C, dist z x < r ∧ z.val ∈ C i
  by_cases hex : ∃ i, meets i
  · let i := Nat.find hex
    obtain ⟨u, hux, hui⟩ := Nat.find_spec hex
    change u.val ∈ C i at hui
    have tail (z : carrier C) (hzx : dist z x < r) (hzi : z.val ∉ C i) :
        dist z.val 0 ≤ 17 * t i / 256 := by
      rcases z.property with hz | ⟨j, hj⟩
      · rw [hz, dist_self]
        linarith [ht i]
      · have hm : meets j := ⟨z, hzx, hj⟩
        have hij : i ≤ j := Nat.find_min' hex hm
        have hne : i ≠ j := by
          intro e
          exact hzi (e ▸ hj)
        have h := hsep i j (lt_of_le_of_ne hij hne)
        have tri := dist_triangle z.val (a j) 0
        rw [hrad j] at tri
        linarith [hsmall j z.val hj]
    by_cases hone : ∀ z : carrier C, dist z x < r → z.val ∈ C i
    · let xx : C i := ⟨x.val, hone x (by simpa using hr)⟩
      obtain ⟨s, hs, hcov⟩ := hd i xx r hr
      refine ⟨s.image (inc i), (Finset.card_image_le.trans hs).trans (le_max_left _ _), ?_⟩
      intro z hz
      let zz : C i := ⟨z.val, hone z hz⟩
      obtain ⟨c, hc, hzc⟩ := hcov zz (show dist zz xx < r from hz)
      exact ⟨inc i c, Finset.mem_image_of_mem _ hc, hzc⟩
    · push_neg at hone
      obtain ⟨v, hvx, hvi⟩ := hone
      have hv := tail v hvx hvi
      have hu := hsmall i u.val hui
      have low := dist_triangle (a i) u.val 0
      rw [hrad i, dist_comm (a i) u.val] at low
      have mid := dist_triangle u.val v.val 0
      have across : dist u.val v.val < 2 * r := by
        calc
          dist u v ≤ dist u x + dist x v := dist_triangle _ _ _
          _ < 2 * r := by rw [dist_comm x v]; linarith
      have large : 17 * t i / 256 < r / 2 := by linarith [ht i]
      let p := inc i ⟨a i, ha i⟩
      refine ⟨{p, o}, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by simpa using le_max_right b 2)
      · intro z hz
        by_cases hzi : z.val ∈ C i
        · refine ⟨p, by simp, ?_⟩
          change dist z.val (a i) < r / 2
          linarith [hsmall i z.val hzi, ht i]
        · exact ⟨o, by simp, (tail z hz hzi).trans_lt large⟩
  · refine ⟨{o}, ?_, ?_⟩
    · simpa using (show 1 ≤ max b 2 by omega)
    · intro z hz
      rcases z.property with h | ⟨j, hj⟩
      · refine ⟨o, by simp, ?_⟩
        change dist z.val 0 < r / 2
        rw [h, dist_self]
        linarith
      · exact (hex ⟨j, z, hz, hj⟩).elim

end ClusterGluing

#check lp.single
#check lp.norm_single
#check Set.Finite.isBounded
#check Bornology.IsBounded.exists_norm_le
#check EuclideanSpace.single
#check EuclideanSpace.norm_eq
#check LinearIsometry.extend
#check LinearIsometry.ofBounds
#check EuclideanSpace.equiv



end Problem
