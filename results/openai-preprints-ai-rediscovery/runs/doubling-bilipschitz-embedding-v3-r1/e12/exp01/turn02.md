```lean
namespace SparsePeel

def HalfCovers (X : Type*) [PseudoMetricSpace X] (b : ℕ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r →
    ∃ C : Finset X, C.card ≤ b ∧
      ∀ y : X, dist y x < r → ∃ c ∈ C, dist y c < r / 2

theorem cover_pow {X : Type*} [PseudoMetricSpace X] {b : ℕ}
    (hb : HalfCovers X b) (x : X) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ C : Finset X, C.card ≤ b^n ∧
      ∀ y : X, dist y x < (2 : ℝ)^n * a → ∃ c ∈ C, dist y c < a := by
  classical
  induction n generalizing x with
  | zero =>
    exact ⟨{x}, by simp, fun y hy => ⟨x, by simp, by simpa using hy⟩⟩
  | succ n ih =>
    obtain ⟨C, hC, hc⟩ := hb x ((2 : ℝ)^(n+1)*a) (by positivity)
    choose U hU hu using ih
    refine ⟨C.biUnion U, ?_, ?_⟩
    · calc
        _ ≤ ∑ c ∈ C, (U c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C, b^n := Finset.sum_le_sum fun c _ => hU c
        _ = C.card * b^n := by simp
        _ ≤ b * b^n := Nat.mul_le_mul_right _ hC
        _ = b^(n+1) := by rw [pow_succ, mul_comm]
    · intro y hy
      obtain ⟨c, hcC, hyc⟩ := hc y hy
      rw [pow_succ] at hyc
      obtain ⟨u, huU, hyu⟩ := hu c y (by linarith only [hyc])
      exact ⟨u, Finset.mem_biUnion.mpr ⟨c, hcC, huU⟩, hyu⟩

theorem base_image_doubling
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {b n : ℕ} (hb : HalfCovers X b)
    (p : X → Y) (onto : Function.Surjective p) (h : X → ℝ)
    (K : ℝ) (hK : 1 ≤ K) (hn : 32*K^2 ≤ (2 : ℝ)^n)
    (lip : ∀ x y, dist (p x) (p y) ≤ K * dist x y)
    (height : ∀ x y, h x ≤ h y + dist (p x) (p y))
    (recover : ∀ x y, dist x y < h x → dist x y ≤ K * dist (p x) (p y))
    (coarse : ∀ x y, dist x y ≤ K * (dist (p x) (p y) + max (h x) (h y))) :
    HalfCovers Y (b^n * b^n) := by
  classical
  intro o r hr
  obtain ⟨x, rfl⟩ := onto o
  let M := max r (h x)
  let δ := r / (2*K)
  have hrM : r ≤ M := le_max_left _ _
  have hxM : h x ≤ M := le_max_right _ _
  have hM : 0 < M := hr.trans_le hrM
  have hK0 : 0 < K := by linarith
  have hδ : 0 < δ := div_pos hr (by positivity)
  have outerScale : K*(3*M) ≤ (2 : ℝ)^n * (M/8) := by
    have hk : 24*K ≤ (2 : ℝ)^n := by
      nlinarith only [hn, hK, mul_nonneg (sub_nonneg.mpr hK) hK0.le]
    linarith only [mul_le_mul_of_nonneg_right hk hM.le]
  have innerScale : K*(5*r) ≤ (2 : ℝ)^n * δ := by
    dsimp only [δ]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2*K)]
    nlinarith only [mul_le_mul_of_nonneg_right hn hr.le,
      mul_nonneg (sq_nonneg K) hr.le]
  have outer (y : X) (hy : dist (p y) (p x) < r) :
      dist y x < (2 : ℝ)^n * (M/8) := by
    have hm : max (h y) (h x) ≤ 2*M :=
      max_le (by linarith only [height y x, hxM, hrM, hy])
        (by linarith only [hxM, hM])
    exact (coarse y x).trans_lt
      ((mul_lt_mul_of_pos_left (by linarith only [hm, hrM, hy]) hK0).trans_le outerScale)
  obtain ⟨C, hC, hc⟩ := cover_pow hb x (M/8) (by positivity) n
  have tile (c : X) : ∃ T : Finset Y, T.card ≤ b^n ∧
      ∀ y : X, dist (p y) (p x) < r → dist y c < M/8 →
        ∃ v ∈ T, dist (p y) v < r/2 := by
    by_cases H : ∃ z : X, dist (p z) (p x) < r ∧ dist z c < M/8
    · obtain ⟨z, hz, hzc⟩ := H
      obtain ⟨U, hU, hu⟩ := cover_pow hb z δ hδ n
      refine ⟨U.image p, Finset.card_image_le.trans hU, ?_⟩
      intro y hy hyc
      have baseDist : dist (p y) (p z) < 2*r := by
        have T := dist_triangle (p y) (p x) (p z)
        rw [dist_comm (p x) (p z)] at T
        linarith only [T, hy, hz]
      have sourceDist : dist y z < K*(5*r) := by
        by_cases low : h x ≤ 2*r
        · have hm : max (h y) (h z) ≤ 3*r :=
            max_le (by linarith only [height y x, low, hy])
              (by linarith only [height z x, low, hz])
          exact (coarse y z).trans_lt
            (mul_lt_mul_of_pos_left (by linarith only [baseDist, hm]) hK0)
        · have high : 2*r < h x := lt_of_not_ge low
          have eqM : M = h x := max_eq_right (by linarith only [hr, high])
          have T := dist_triangle y c z
          rw [dist_comm c z] at T
          have Hx := height x y
          rw [dist_comm (p x) (p y)] at Hx
          rw [eqM] at hyc hzc
          have small : dist y z < h y := by
            linarith only [hr, high, T, hyc, hzc, Hx, hy]
          exact (recover y z small).trans_lt
            (mul_lt_mul_of_pos_left (by linarith only [baseDist, hr]) hK0)
      obtain ⟨u, huU, hyu⟩ := hu y (sourceDist.trans_le innerScale)
      refine ⟨p u, Finset.mem_image_of_mem p huU, (lip y u).trans_lt ?_⟩
      calc
        K * dist y u < K * δ := mul_lt_mul_of_pos_left hyu hK0
        _ = r/2 := by dsimp only [δ]; field_simp [ne_of_gt hK0] <;> ring
    · exact ⟨∅, by simp, fun y hy hyc => (H ⟨y, hy, hyc⟩).elim⟩
  choose T hT ht using tile
  refine ⟨C.biUnion T, ?_, ?_⟩
  · calc
      _ ≤ ∑ c ∈ C, (T c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, b^n := Finset.sum_le_sum fun c _ => hT c
      _ = C.card * b^n := by simp
      _ ≤ b^n * b^n := Nat.mul_le_mul_right _ hC
  · intro w hw
    obtain ⟨y, rfl⟩ := onto w
    obtain ⟨c, hcC, hyc⟩ := hc y (outer y hw)
    obtain ⟨v, hv, hyv⟩ := ht c y hw hyc
    exact ⟨v, Finset.mem_biUnion.mpr ⟨c, hcC, hv⟩, hyv⟩

theorem collapsed_pair_heights {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X → Y) (h : X → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (height : ∀ x y, h x ≤ h y + dist (p x) (p y))
    (recover : ∀ x y, dist x y < h x → dist x y ≤ K * dist (p x) (p y))
    (coarse : ∀ x y, dist x y ≤ K * (dist (p x) (p y) + max (h x) (h y)))
    (x y : X) (bad : 4*K * dist (p x) (p y) < dist x y) :
    max (h x) (h y) ≤ dist x y ∧ dist x y < 2*K * min (h x) (h y) := by
  have hpos : 0 ≤ K := by linarith
  have hd := mul_nonneg hpos (dist_nonneg : 0 ≤ dist (p x) (p y))
  have fail : K * dist (p x) (p y) < dist x y := by linarith only [hd, bad]
  have L : h x ≤ dist x y := by
    by_contra! H
    exact (not_le_of_gt fail) (recover x y H)
  have R : h y ≤ dist x y := by
    by_contra! H
    rw [dist_comm x y] at H
    have T := recover y x H
    rw [dist_comm y x, dist_comm (p y) (p x)] at T
    exact (not_le_of_gt fail) T
  refine ⟨max_le L R, ?_⟩
  have gap : max (h x) (h y) ≤ min (h x) (h y) + dist (p x) (p y) := by
    rcases le_total (h x) (h y) with H | H
    · rw [max_eq_right H, min_eq_left H, dist_comm (p x) (p y)]
      exact height y x
    · rw [max_eq_left H, min_eq_right H]
      exact height x y
  have T := mul_le_mul_of_nonneg_left gap hpos
  linarith only [coarse x y, bad, T]

end SparsePeel
```
