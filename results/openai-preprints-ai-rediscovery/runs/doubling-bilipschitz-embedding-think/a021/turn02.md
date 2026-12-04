```lean
namespace CylinderSlice

open scoped BigOperators

private def debt (q : ℕ → ℕ) (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => debt q K n + (q (n+1) - q n) - K

private theorem lag {q : ℕ → ℕ} (hq : Monotone q) (K t s : ℕ) (ht : t ≤ s) :
    q s ≤ q t + K * (s-t) + debt q K s := by
  induction s with
  | zero =>
    have : t = 0 := by omega
    simp [this, debt]
  | succ s ih =>
    by_cases he : t = s+1
    · subst t
      simp
    · have h := ih (by omega)
      have hd : s+1-t = (s-t)+1 := by omega
      have hm := hq (Nat.le_succ s)
      have rec : debt q K (s+1) = debt q K s + (q (s+1) - q s) - K := rfl
      rw [hd, Nat.mul_succ]
      omega

private theorem spent {q : ℕ → ℕ} (hq : Monotone q) (K s : ℕ) :
    (∑ z ∈ Finset.range s, if debt q K (z+1) = 0 then 0 else K) +
      debt q K s ≤ q s := by
  induction s with
  | zero => simp [debt]
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hm := hq (Nat.le_succ s)
    have rec : debt q K (s+1) = debt q K s + (q (s+1) - q s) - K := rfl
    by_cases he : debt q K (s+1) = 0
    · rw [if_pos he, he]
      omega
    · rw [if_neg he]
      omega

private theorem majority {I : Type*} [Fintype I] [Nonempty I]
    (q : I → ℕ → ℕ) (hq : ∀ i, Monotone (q i)) (H N K : ℕ)
    (hend : ∀ i, q i H ≤ N) (hbudget : 2*N < H*K) :
    ∃ z < H, ∃ A : Finset I, Fintype.card I < 2*A.card ∧
      ∀ i ∈ A, ∀ t ≤ z+1, q i (z+1) ≤ q i t + K*((z+1)-t) := by
  classical
  let G (z : ℕ) := Finset.univ.filter (fun i => debt (q i) K (z+1) = 0)
  let W (i : I) (z : ℕ) := if debt (q i) K (z+1) = 0 then 0 else K
  have total : (∑ z ∈ Finset.range H, ∑ i : I, W i z) ≤ Fintype.card I*N := calc
    _ = ∑ i : I, ∑ z ∈ Finset.range H, W i z := Finset.sum_comm
    _ ≤ ∑ _i : I, N := by
      apply Finset.sum_le_sum
      intro i _
      have h := spent (hq i) K H
      change (∑ z ∈ Finset.range H, W i z) + debt (q i) K H ≤ q i H at h
      exact (Nat.le_add_right _ _).trans (h.trans (hend i))
    _ = _ := by simp [nsmul_eq_mul]
  by_cases ex : ∃ z < H, Fintype.card I < 2*(G z).card
  · obtain ⟨z,hz,hg⟩ := ex
    refine ⟨z,hz,G z,hg,?_⟩
    intro i hi t ht
    have he := (Finset.mem_filter.mp hi).2
    simpa only [he, add_zero] using lag (hq i) K t (z+1) ht
  · have per (z : ℕ) (hz : z < H) : Fintype.card I*K ≤ 2*∑ i : I, W i z := by
      have few : 2*(G z).card ≤ Fintype.card I :=
        le_of_not_gt (fun h => ex ⟨z,hz,h⟩)
      have split : (G z).card*K + (∑ i : I, W i z) = Fintype.card I*K := calc
        _ = (∑ _i ∈ G z, K) + ∑ i : I, W i z := by simp [nsmul_eq_mul]
        _ = ∑ i : I, ((if debt (q i) K (z+1) = 0 then K else 0) + W i z) := by
          rw [Finset.sum_add_distrib]
          dsimp only [G]
          rw [Finset.sum_filter]
        _ = ∑ _i : I, K := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : debt (q i) K (z+1) = 0 <;> simp [W,h]
        _ = _ := by simp [nsmul_eq_mul]
      have h := Nat.mul_le_mul_right K few
      rw [Nat.mul_assoc] at h
      omega
    have low : H*(Fintype.card I*K) ≤ 2*(∑ z ∈ Finset.range H, ∑ i : I, W i z) := calc
      _ = ∑ _z ∈ Finset.range H, Fintype.card I*K := by simp [nsmul_eq_mul]
      _ ≤ ∑ z ∈ Finset.range H, 2*∑ i : I, W i z :=
        Finset.sum_le_sum (fun z hz => per z (Finset.mem_range.mp hz))
      _ = _ := (Finset.mul_sum ..).symm
    have contra : Fintype.card I*(H*K) ≤ Fintype.card I*(2*N) := calc
      _ = H*(Fintype.card I*K) := by ring
      _ ≤ _ := low
      _ ≤ 2*(Fintype.card I*N) := Nat.mul_le_mul_left 2 total
      _ = _ := by ring
    exact False.elim ((not_lt_of_ge contra)
      (Nat.mul_lt_mul_of_pos_left hbudget (Fintype.card_pos (α := I))))

/-- Slice a discrete cylinder chart in `ℝ × Y` to eliminate its real coordinate.
The retained fraction and the distortion bound are independent of the number of
tracks, their diameter, and their minimum separation once the vertical mesh is
smaller than the lower separation. Only the distinguished height coordinate
needs to make net progress; it need not be monotone on any track. -/
theorem majority_dimension_drop {I Y : Type*} [MetricSpace I] [Fintype I] [Nonempty I]
    [PseudoMetricSpace Y] (h : I → ℕ → ℝ) (g : I → ℕ → Y)
    (N H K : ℕ) (a : ℝ) (ha : a ≤ 1)
    (hmesh : ∀ i j : I, i ≠ j → 1 ≤ a*dist i j)
    (hstart : ∀ i, h i 0 < 1) (hend : ∀ i, (H : ℝ) ≤ h i N)
    (hstep : ∀ i t, h i (t+1) ≤ h i t + 1)
    (hskew : ∀ i j t, h j t - h i t ≤ dist i j)
    (hupper : ∀ i j (t u : ℕ),
      dist (g i t) (g j u) ≤ dist i j + |(t : ℝ) - (u : ℝ)|)
    (hlower : ∀ i j t u, a*dist i j ≤
      max |h i t - h j u| (dist (g i t) (g j u)))
    (hbudget : 2*N < H*K) :
    ∃ A : Finset I, Fintype.card I < 2*A.card ∧ ∃ f : I → Y,
      ∀ i ∈ A, ∀ j ∈ A, a*dist i j ≤ dist (f i) (f j) ∧
        dist (f i) (f j) ≤ (1 + 2*(K : ℝ))*dist i j := by
  classical
  have reach (i : I) (s : ℕ) : ∃ t : ℕ, ((min s H : ℕ) : ℝ) ≤ h i t :=
    ⟨N, (show ((min s H : ℕ) : ℝ) ≤ (H : ℝ) by exact_mod_cast min_le_right s H).trans
      (hend i)⟩
  let q (i : I) (s : ℕ) := if s = 0 then 0 else Nat.find (reach i s)
  have first (i : I) (t s : ℕ) (hit : ((min s H : ℕ) : ℝ) ≤ h i t) :
      q i s ≤ t := by
    by_cases hs : s = 0
    · simp [q,hs]
    · simpa only [q,if_neg hs] using Nat.find_min' (reach i s) hit
  have hit (i : I) (s : ℕ) (hs : s ≠ 0) :
      ((min s H : ℕ) : ℝ) ≤ h i (q i s) := by
    simpa only [q,if_neg hs] using Nat.find_spec (reach i s)
  have monoQ (i : I) : Monotone (q i) := by
    intro s t hst
    by_cases ht : t = 0
    · have hs : s = 0 := by omega
      simp [hs,ht]
    · apply first
      apply le_trans _ (hit i t ht)
      exact_mod_cast min_le_min_right H hst
  obtain ⟨z,hz,A,hA,good⟩ := majority q monoQ H N K
    (fun i => first i N H (by simpa using hend i)) hbudget
  let s := z+1
  have hs : s ≤ H := hz
  have hs1 : 1 ≤ s := Nat.succ_pos z
  have slab (i : I) : (s : ℝ) ≤ h i (q i s) ∧ h i (q i s) < (s : ℝ)+1 := by
    have L : (s : ℝ) ≤ h i (q i s) := by
      simpa only [min_eq_left hs] using hit i s (by omega)
    refine ⟨L,?_⟩
    cases e : q i s with
    | zero =>
      rw [e] at L
      have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      linarith [hstart i]
    | succ v =>
      have prev : h i v < (s : ℝ) := by
        by_contra hn
        have ht := first i v s (by simpa only [min_eq_left hs] using le_of_not_gt hn)
        omega
      linarith only [prev, hstep i v]
  have clock (i j : I) (hi : i ∈ A) (hne : i ≠ j) :
      (q i s : ℝ) - (q j s : ℝ) ≤ 2*(K : ℝ)*dist i j := by
    let m : ℕ := ⌈dist i j⌉₊
    have hd : dist i j ≤ (m : ℝ) := Nat.le_ceil _
    have near : q i (s-m) ≤ q j s := by
      by_cases hm : m ≤ s
      · apply first
        rw [min_eq_left (show s-m ≤ H by omega), Nat.cast_sub hm]
        linarith only [(slab j).1, hskew i j (q j s), hd]
      · simp [show s-m = 0 by omega, q]
    have l := good i hi (s-m) (Nat.sub_le ..)
    change q i s ≤ q i (s-m) + K*(s-(s-m)) at l
    have hn : q i s ≤ q j s + K*m :=
      l.trans (Nat.add_le_add near (Nat.mul_le_mul_left K (by omega)))
    have hr : (q i s : ℝ) ≤ (q j s : ℝ) + (K : ℝ)*(m : ℝ) := by exact_mod_cast hn
    have sep : 1 ≤ dist i j :=
      (hmesh i j hne).trans (by simpa using mul_le_mul_of_nonneg_right ha
        (dist_nonneg : 0 ≤ dist i j))
    have round : (m : ℝ) < dist i j + 1 := Nat.ceil_lt_add_one dist_nonneg
    have B := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ 2*dist i j by linarith)
      (Nat.cast_nonneg K : 0 ≤ (K : ℝ))
    linarith only [B,hr]
  refine ⟨A,hA,fun i => g i (q i s),?_⟩
  intro i hi j hj
  by_cases e : i = j
  · subst j
    simp
  · have c := clock i j hi e
    have d := clock j i hj e.symm
    rw [dist_comm j i] at d
    have B : |(q i s : ℝ) - (q j s : ℝ)| ≤ 2*(K : ℝ)*dist i j :=
      abs_le.mpr ⟨by linarith only [d],c⟩
    have small : |h i (q i s) - h j (q j s)| < 1 :=
      abs_lt.mpr ⟨by linarith only [(slab i).1,(slab j).2],
        by linarith only [(slab j).1,(slab i).2]⟩
    constructor
    · by_contra hn
      exact (not_lt_of_ge (hlower i j (q i s) (q j s)))
        (max_lt (small.trans_le (hmesh i j e)) (lt_of_not_ge hn))
    · linarith only [B,hupper i j (q i s) (q j s)]

end CylinderSlice
```
