```lean
namespace RoutedFork

def ShortRoute {S : Type*} [PseudoMetricSpace S] (edges : Set (S × S))
    (x y : S) (budget : ℝ) : Prop :=
  ∃ (m : ℕ) (u : ℕ → S), u 0 = x ∧ u m = y ∧
    (∀ i < m, (u i, u (i + 1)) ∈ edges) ∧
    (∑ i ∈ Finset.range m, dist (u i) (u (i + 1))) ≤ budget

private theorem route_bound {S Y : Type*} [PseudoMetricSpace S] [PseudoMetricSpace Y]
    {edges : Set (S × S)} {f : S → Y} {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ p ∈ edges, dist (f p.1) (f p.2) ≤ C * dist p.1 p.2)
    {x y : S} {B : ℝ} (hr : ShortRoute edges x y B) :
    dist (f x) (f y) ≤ C * B := by
  obtain ⟨m, u, hx, hy, hstep, hsum⟩ := hr
  have walk (j : ℕ) (hj : j ≤ m) :
      dist (f (u 0)) (f (u j)) ≤ C * ∑ i ∈ Finset.range j, dist (u i) (u (i+1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : j < m := by omega
      rw [Finset.sum_range_succ, mul_add]
      exact (dist_triangle (f (u 0)) (f (u j)) (f (u (j+1)))).trans
        (add_le_add (ih h.le) (hcap _ (hstep j h)))
  simpa only [hx, hy] using (walk m le_rfl).trans (mul_le_mul_of_nonneg_left hsum hC)

def HyperplaneChart (X E : Type*) [PseudoMetricSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (D : ℝ) : Prop :=
  ∃ e : E, ‖e‖ = 1 ∧ ∃ (g : X → E) (a : ℝ), 0 < a ∧
    (∀ x, inner ℝ (g x) e = 0) ∧
    ∀ x y, a * dist x y / 2 ≤ dist (g x) (g y) ∧
      dist (g x) (g y) ≤ D * (a * dist x y)

private theorem lens_chart {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : X → E) (u w : E) (s a D A B : ℝ)
    (ha : 0 < a) (hd : 0 < dist w u)
    (hsep : ∀ x y : X, x ≠ y → s ≤ dist x y)
    (hv : ∀ x y, a * dist x y ≤ dist (v x) (v y) ∧
      dist (v x) (v y) ≤ D * (a * dist x y))
    (hA : ∀ x, dist (v x) u ≤ A) (hB : ∀ x, dist (v x) w ≤ B)
    (hthin : A + B - dist w u ≤ a * s / 2) : HyperplaneChart X E D := by
  let d := dist w u
  let e : E := d⁻¹ • (w - u)
  have hd' : 0 < d := hd
  have hn : ‖w - u‖ = d := (dist_eq_norm w u).symm
  have he : ‖e‖ = 1 := by
    change ‖d⁻¹ • (w - u)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd'), hn,
      inv_mul_cancel₀ hd'.ne']
  let z (p : E) := inner ℝ p e
  have scalar (p q : E) : z p - z q ≤ dist p q := calc
    _ = inner ℝ (p-q) e := by simp only [z, inner_sub_left]
    _ ≤ ‖p-q‖ * ‖e‖ := real_inner_le_norm _ _
    _ = dist p q := by rw [he, mul_one, dist_eq_norm]
  have spanEq : z w - z u = d := calc
    _ = inner ℝ (w-u) e := by simp only [z, inner_sub_left]
    _ = d⁻¹ * d^2 := by
      simp only [e, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    _ = d := by field_simp [hd'.ne'] <;> ring
  change A + B - d ≤ a * s / 2 at hthin
  have width (x y : X) : z (v x) - z (v y) ≤ a * s / 2 := by
    have H := scalar w (v y)
    rw [dist_comm w (v y)] at H
    linarith only [H, scalar (v x) u, hA x, hB y, spanEq, hthin]
  let g (x : X) := v x - z (v x) • e
  refine ⟨e, he, g, a, ha, ?_, ?_⟩
  · intro x
    simp [g, z, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  · intro x y
    by_cases hxy : x = y
    · subst y
      simp
    have decomp : g x - g y = (v x - v y) - (z (v x) - z (v y)) • e := by
      dsimp only [g]
      rw [sub_smul]
      abel
    have hip : inner ℝ (v x - v y) e = z (v x) - z (v y) := by
      simp only [inner_sub_left, z]
    have energy : dist (g x) (g y)^2 =
        dist (v x) (v y)^2 - (z (v x) - z (v y))^2 := calc
      _ = ‖(v x - v y) - (z (v x) - z (v y)) • e‖^2 := by rw [dist_eq_norm, decomp]
      _ = _ := by
        rw [norm_sub_sq_real]
        simp only [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, hip, dist_eq_norm] <;> ring
    have sep := mul_le_mul_of_nonneg_left (hsep x y hxy) ha.le
    have small : |z (v x) - z (v y)| ≤ a * dist x y / 2 := by
      apply abs_le.mpr
      constructor <;> linarith only [sep, width x y, width y x]
    have smallSq := pow_le_pow_left₀ (abs_nonneg _) small 2
    rw [sq_abs] at smallSq
    have loSq := pow_le_pow_left₀ (mul_nonneg ha.le dist_nonneg) (hv x y).1 2
    have ng : 0 ≤ dist (g x) (g y) := dist_nonneg
    have nv : 0 ≤ dist (v x) (v y) := dist_nonneg
    constructor
    · by_contra! h
      have T := mul_pos (sub_pos.mpr h)
        (show 0 < a * dist x y / 2 + dist (g x) (g y) by linarith only [ng, h])
      nlinarith only [energy, loSq, smallSq, T, sq_nonneg (a * dist x y)]
    · refine le_trans ?_ (hv x y).2
      by_contra! h
      have T := mul_pos (sub_pos.mpr h)
        (show 0 < dist (g x) (g y) + dist (v x) (v y) by linarith only [nv, h])
      nlinarith only [energy, T, sq_nonneg (z (v x) - z (v y))]

/-- Short routes may share vertices and edges, have unequal arm budgets, and use
arbitrarily many subdivisions. A sufficiently deep hierarchy forces a chart of
the transverse sample into one common hyperplane. -/
theorem routed_fork_dimension_drop
    {X S E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace S] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (N : ℕ) (s δ D : ℝ) (hs : 0 < s)
    (hδ : 0 < δ) (hD : 1 ≤ D) (hN : D < 1 + (N : ℝ) * δ)
    (hsep : ∀ x y : X, x ≠ y → s ≤ dist x y)
    (edges : ℕ → Set (S × S))
    (root : ∃ p ∈ edges 0, 0 < dist p.1 p.2)
    (fork : ∀ n < N, ∀ p ∈ edges n, 0 < dist p.1 p.2 →
      ∃ (u : X → S) (a A B : ℝ), 0 < a ∧
        4 * δ * dist p.1 p.2 ≤ a * s ∧
        A + B ≤ dist p.1 p.2 + a * s / (4 * D) ∧
        (∀ x y, dist (u x) (u y) = a * dist x y) ∧
        ∀ x, ShortRoute (edges (n+1)) p.1 (u x) A ∧
          ShortRoute (edges (n+1)) (u x) p.2 B)
    (f : S → E) (hf : ∀ x y, dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ D * dist x y) : HyperplaneChart X E D := by
  classical
  by_contra hno
  let q (n : ℕ) := 1 + (n : ℝ) * δ
  have qpos (n : ℕ) : 0 < q n := by dsimp only [q]; positivity
  have step (n : ℕ) : q (n+1) = q n + δ := by
    simp only [q, Nat.cast_add, Nat.cast_one, add_mul, one_mul] <;> ring
  have hDpos : 0 < D := by linarith
  have grow (n : ℕ) (hn : n ≤ N) : ∃ p ∈ edges n, 0 < dist p.1 p.2 ∧
      q n * dist p.1 p.2 ≤ dist (f p.1) (f p.2) := by
    induction n with
    | zero =>
      obtain ⟨p, hp, hd⟩ := root
      exact ⟨p, hp, hd, by simpa [q] using (hf p.1 p.2).1⟩
    | succ n ih =>
      have hlt : n < N := by omega
      obtain ⟨p, hp, hd, stretch⟩ := ih hlt.le
      by_contra missing
      let M := min D (q (n+1))
      have hM : 0 ≤ M := le_min hDpos.le (qpos _).le
      have cap (z : S × S) (hz : z ∈ edges (n+1)) :
          dist (f z.1) (f z.2) ≤ M * dist z.1 z.2 := by
        by_cases h : 0 < dist z.1 z.2
        · have H : dist (f z.1) (f z.2) ≤ q (n+1) * dist z.1 z.2 :=
            le_of_lt (lt_of_not_ge (fun hh => missing ⟨z, hz, h, hh⟩))
          by_cases h' : D ≤ q (n+1)
          · simpa only [M, min_eq_left h'] using (hf z.1 z.2).2
          · simpa only [M, min_eq_right (le_of_not_ge h')] using H
        · have H : dist z.1 z.2 = 0 := le_antisymm (le_of_not_gt h) dist_nonneg
          simpa only [H, mul_zero] using (hf z.1 z.2).2
      obtain ⟨u, a, A, B, ha, gap, budget, hiso, routes⟩ := fork n hlt p hp hd
      have cost : M * (A+B) ≤ (q n + δ) * dist p.1 p.2 + a*s/4 := calc
        _ ≤ M * (dist p.1 p.2 + a*s/(4*D)) := mul_le_mul_of_nonneg_left budget hM
        _ = M * dist p.1 p.2 + M * (a*s/(4*D)) := mul_add .. 
        _ ≤ q (n+1) * dist p.1 p.2 + D * (a*s/(4*D)) :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_right ..) hd.le)
            (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
        _ = _ := by rw [step]; field_simp [hDpos.ne'] <;> ring
      have hfw : 0 < dist (f p.2) (f p.1) := by
        rw [dist_comm (f p.2) (f p.1)]
        exact hd.trans_le (hf p.1 p.2).1
      apply hno
      apply lens_chart (fun x => f (u x)) (f p.1) (f p.2) s a D (M*A) (M*B) ha hfw hsep
      · intro x y
        simpa only [hiso] using hf (u x) (u y)
      · intro x
        rw [dist_comm (f (u x)) (f p.1)]
        exact route_bound hM cap (routes x).1
      · intro x
        exact route_bound hM cap (routes x).2
      · rw [dist_comm (f p.2) (f p.1)]
        nlinarith only [cost, gap, stretch]
  obtain ⟨p, _, hd, stretch⟩ := grow N le_rfl
  exact (not_lt_of_ge (stretch.trans (hf p.1 p.2).2)) (mul_lt_mul_of_pos_right hN hd)

end RoutedFork
```
