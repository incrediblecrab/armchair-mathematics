```lean
open scoped BigOperators

namespace MildCertificate

section Slab
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def increment (B : X →L[ℝ] X →L[ℝ] Y) (w x : X) : Y :=
  B (w + x) x + B x w

private theorem bilinear_cap (B : X →L[ℝ] X →L[ℝ] Y) {K U V : ℝ}
    (hB : ‖B‖ ≤ K) {a b : X} (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ V) :
    ‖B a b‖ ≤ K * U * V := by
  have hK := (norm_nonneg B).trans hB
  exact ((B a).le_opNorm b).trans
    (mul_le_mul ((B.le_opNorm a).trans (mul_le_mul hB ha (norm_nonneg a) hK))
      hb (norm_nonneg b) (mul_nonneg hK ((norm_nonneg a).trans ha)))

theorem increment_bound (B : X →L[ℝ] X →L[ℝ] Y) {K W R : ℝ}
    (hB : ‖B‖ ≤ K) {w x : X} (hw : ‖w‖ ≤ W) (hx : ‖x‖ ≤ R) :
    ‖increment B w x‖ ≤ K * (2 * W * R + R^2) := calc
  _ ≤ ‖B (w + x) x‖ + ‖B x w‖ := norm_add_le _ _
  _ ≤ K * (W + R) * R + K * R * W :=
    add_le_add (bilinear_cap B hB ((norm_add_le _ _).trans (add_le_add hw hx)) hx)
      (bilinear_cap B hB hx hw)
  _ = _ := by ring

theorem increment_lipschitz (B : X →L[ℝ] X →L[ℝ] Y) {K W R : ℝ}
    (hB : ‖B‖ ≤ K) {w x y : X} (hw : ‖w‖ ≤ W) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖increment B w x - increment B w y‖ ≤ 2 * K * (W + R) * ‖x - y‖ := by
  have he : increment B w x - increment B w y =
      B (w + x) (x - y) + B (x - y) (w + y) := by
    simp only [increment, map_add, map_sub, add_apply, sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖B (w + x) (x - y)‖ + ‖B (x - y) (w + y)‖ := norm_add_le _ _
    _ ≤ K * (W + R) * ‖x - y‖ + K * ‖x - y‖ * (W + R) :=
      add_le_add (bilinear_cap B hB ((norm_add_le _ _).trans (add_le_add hw hx)) le_rfl)
        (bilinear_cap B hB le_rfl ((norm_add_le _ _).trans (add_le_add hw hy)))
    _ = _ := by ring

private theorem slab_solve [CompleteSpace X] (B : X →L[ℝ] X →L[ℝ] X)
    (w h : X) {K W R : ℝ} (hB : ‖B‖ ≤ K) (hw : ‖w‖ ≤ W) (hR : 0 ≤ R)
    (hb : ‖h‖ + K * (2 * W * R + R^2) ≤ R) (hc : 2 * K * (W + R) < 1) :
    ∃ x : X, ‖x‖ ≤ R ∧ x = h + increment B w x := by
  let S := ↥(Metric.closedBall (0 : X) R)
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty S := ⟨⟨0, by simpa [Metric.mem_closedBall] using hR⟩⟩
  have bound (x : S) : ‖(x : X)‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
  let T (x : S) : S := ⟨h + increment B w (x : X), by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans
      ((add_le_add le_rfl (increment_bound B hB hw (bound x))).trans hb)⟩
  let c : NNReal := ⟨2 * K * (W + R), by
    have := (norm_nonneg B).trans hB
    have := (norm_nonneg w).trans hw
    positivity⟩
  have hT : ContractingWith c T := by
    refine ⟨(show 2 * K * (W + R) < (1 : ℝ) from hc), ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (h + increment B w (x : X)) (h + increment B w (y : X)) ≤
      (2 * K * (W + R)) * dist (x : X) (y : X)
    have cancel (a b : X) : h + a - (h + b) = a - b := by abel
    simpa only [dist_eq_norm, cancel] using
      (increment_lipschitz B hB hw (bound x) (bound y))
  let a := ContractingWith.fixedPoint T hT
  have ha : T a = a := hT.fixedPoint_isFixedPt
  exact ⟨(a : X), bound a, (congrArg (fun z : S => (z : X)) ha).symm⟩

end Slab

section Causal
variable {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

def past (B : ∀ j i, X i →L[ℝ] X i →L[ℝ] X j) (w e : ∀ j, X j) (j : ℕ) : X j :=
  ∑ i ∈ Finset.range j, increment (B j i) (w i) (e i)

theorem causal_certificate [∀ i, CompleteSpace (X i)]
    (B : ∀ j i, X i →L[ℝ] X i →L[ℝ] X j) (d w : ∀ j, X j)
    (N : ℕ) (K : ℝ) (W R : ℕ → ℝ)
    (hB : ∀ j < N, ∀ i ≤ j, ‖B j i‖ ≤ K)
    (hw : ∀ i < N, ‖w i‖ ≤ W i) (hr : ∀ i < N, 0 ≤ R i)
    (hb : ∀ j < N, ‖d j‖ + ∑ i ∈ Finset.range (j+1),
      K * (2 * W i * R i + (R i)^2) ≤ R j)
    (hc : ∀ j < N, 2 * K * (W j + R j) < 1) :
    ∃ e : ∀ j, X j, ∀ j < N, ‖e j‖ ≤ R j ∧
      e j = (d j + past B w e j) + increment (B j j) (w j) (e j) := by
  classical
  suffices H : ∀ n ≤ N, ∃ e : ∀ j, X j, ∀ j < n, ‖e j‖ ≤ R j ∧
      e j = (d j + past B w e j) + increment (B j j) (w j) (e j) from H N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨0, fun j hj => by omega⟩
  | succ n ih =>
    intro hn'
    have hn : n < N := hn'
    obtain ⟨e, he⟩ := ih hn.le
    have hsum : ‖past B w e n‖ ≤ ∑ i ∈ Finset.range n, K * (2 * W i * R i + (R i)^2) := by
      unfold past
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      have hin := Finset.mem_range.mp hi
      exact increment_bound _ (hB n hn i hin.le) (hw i (hin.trans hn)) (he i hin).1
    have hbn := hb n hn
    rw [Finset.sum_range_succ, ← add_assoc] at hbn
    obtain ⟨z, hz, heq⟩ := slab_solve (B n n) (w n) (d n + past B w e n)
      (hB n hn n le_rfl) (hw n hn) (hr n hn)
      ((add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hsum)) le_rfl).trans hbn)
      (hc n hn)
    let e' := Function.update e n z
    have hsame (i : ℕ) (hi : i < n) : e' i = e i :=
      Function.update_of_ne hi.ne _ _
    have hhistory (j : ℕ) (hj : j ≤ n) : past B w e' j = past B w e j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsame i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    have hnew : e' n = z := Function.update_self _ _ _
    refine ⟨e', fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hejn
    · rw [hsame j hlt, hhistory j hlt.le]
      exact he j hlt
    · subst j
      rw [hnew, hhistory n le_rfl]
      exact ⟨hz, heq⟩

theorem dyadic_certificate [∀ i, CompleteSpace (X i)]
    (B : ∀ j i, X i →L[ℝ] X i →L[ℝ] X j) (d w : ∀ j, X j)
    (N : ℕ) (K δ : ℝ) (W : ℕ → ℝ)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hB : ∀ j < N, ∀ i ≤ j, ‖B j i‖ ≤ K)
    (hw : ∀ i < N, ‖w i‖ ≤ W i) (hW : ∀ i < N, K * W i ≤ 1/8)
    (hd : ∀ i < N, ‖d i‖ ≤ δ) (hcap : K * (δ * 2^N) ≤ 1/8) :
    ∃ e : ∀ j, X j, ∀ j < N, ‖e j‖ ≤ δ * 2^(j+1) ∧
      e j = (d j + past B w e j) + increment (B j j) (w j) (e j) := by
  let R (i : ℕ) : ℝ := δ * 2^(i+1)
  have hr (i : ℕ) : 0 ≤ R i := by dsimp [R]; positivity
  have hKR (i : ℕ) (hi : i < N) : K * R i ≤ 1/8 := by
    apply le_trans _ hcap
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hδ) hK
  have hterm (i : ℕ) (hi : i < N) :
      K * (2 * W i * R i + (R i)^2) ≤ δ * 2^i := calc
    _ = (2 * (K * W i) + K * R i) * R i := by ring
    _ ≤ (1/2 : ℝ) * R i := by
      apply mul_le_mul_of_nonneg_right _ (hr i)
      linarith only [hW i hi, hKR i hi]
    _ = _ := by simp only [R, pow_succ]; ring
  have hsum (n : ℕ) : δ + ∑ i ∈ Finset.range n, δ * 2^i = δ * 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; ring
  apply causal_certificate B d w N K W R hB hw (fun i _ => hr i)
  · intro j hj
    calc
      _ ≤ δ + ∑ i ∈ Finset.range (j+1), δ * 2^i :=
        add_le_add (hd j hj) (Finset.sum_le_sum fun i hi =>
          hterm i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj))
      _ = R j := hsum (j+1)
  · intro j hj
    nlinarith only [hW j hj, hKR j hj]

end Causal
end MildCertificate
```
