```lean
namespace PlanarSquared

def GridCell {X : Type*} (p q : X → ℝ) (a b h : ℝ) (x : X) : Prop :=
  a ≤ p x ∧ p x < a+h ∧ b ≤ q x ∧ q x < b+h

private theorem slab {a h x : ℝ} (m : ℕ) (hl : a ≤ x)
    (hu : x < a + (m : ℝ)*h) :
    ∃ i : Fin m, a + (i.val : ℝ)*h ≤ x ∧ x < a + (i.val : ℝ)*h + h := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hu
    exact False.elim ((not_lt_of_ge hl) hu)
  | succ m ih =>
    by_cases H : x < a + (m : ℝ)*h
    · obtain ⟨i, hi, hi'⟩ := ih H
      exact ⟨i.castSucc, hi, hi'⟩
    · refine ⟨Fin.last m, le_of_not_gt H, ?_⟩
      change x < a + (m : ℝ)*h + h
      push_cast at hu
      linarith only [hu]

theorem grid_packing {X ι : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (m : ℕ) (hm : 0 < m)
    (gap : ∀ a b h : ℝ, 0 < h →
      ∃ j : Fin m, ¬ ∃ x, GridCell p q (a+(j.val : ℝ)*h) b h x)
    (w : ι → X) (h : ℝ) (hh : 0 < h)
    (t : ℕ) (a b : ℝ) (A : Finset ι)
    (loc : ∀ i ∈ A, GridCell p q a b ((m : ℝ)^t*h) (w i))
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2*h^2 < dist (w i) (w j)) :
    A.card ≤ (m*m-1)^t := by
  classical
  induction t generalizing a b A with
  | zero =>
    simp only [pow_zero, one_mul] at loc
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    obtain ⟨P,Q,R,T⟩ := loc i hi
    obtain ⟨P',Q',R',T'⟩ := loc j hj
    have coord {u v c : ℝ} (hu : c ≤ u) (hu' : u < c+h)
        (hv : c ≤ v) (hv' : v < c+h) : (u-v)^2 ≤ h^2 := by
      have H : 0 ≤ (h-(u-v))*(h+(u-v)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [H]
    linarith only [sep i hi j hj hij, lo (w i) (w j),
      coord P Q P' Q', coord R T R' T']
  | succ t ih =>
    let s := (m : ℝ)^t*h
    have hs : 0 < s := by dsimp [s]; positivity
    have H : (m : ℝ)^(t+1)*h = (m : ℝ)*s := by
      dsimp [s]
      rw [pow_succ]
      ring
    let x0 (j : Fin m) := a + (j.val : ℝ)*s
    let y0 (j : Fin m) := b + (j.val : ℝ)*s
    obtain ⟨j, hgap⟩ := gap a b s hs
    let z : Fin m := ⟨0, hm⟩
    let C : Finset (Fin m × Fin m) := Finset.univ.erase (j,z)
    let B (c : Fin m × Fin m) := A.filter
      (fun i => GridCell p q (x0 c.1) (y0 c.2) s (w i))
    have cnt : C.card = m*m-1 := by
      simp [C, Finset.card_erase_of_mem]
    have sub : A ⊆ C.biUnion B := by
      intro i hi
      have hl := loc i hi
      rw [H] at hl
      obtain ⟨P,Q,R,T⟩ := hl
      obtain ⟨u, hu, hu'⟩ := slab m P Q
      obtain ⟨v, hv, hv'⟩ := slab m R T
      have hne : (u,v) ≠ (j,z) := by
        intro he
        have e₁ : u = j := congrArg Prod.fst he
        have e₂ : v = z := congrArg Prod.snd he
        subst u
        subst v
        exact hgap ⟨w i, hu, hu', by simpa [z] using hv, by simpa [z] using hv'⟩
      exact Finset.mem_biUnion.mpr ⟨(u,v),
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨hi, hu, hu', hv, hv'⟩⟩
    have hc (c : Fin m × Fin m) : (B c).card ≤ (m*m-1)^t :=
      ih (x0 c.1) (y0 c.2) (B c) (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i hi j hj hne => sep i (Finset.mem_filter.mp hi).1
          j (Finset.mem_filter.mp hj).1 hne)
    calc
      A.card ≤ (C.biUnion B).card := Finset.card_le_card sub
      _ ≤ ∑ c ∈ C, (B c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, (m*m-1)^t := Finset.sum_le_sum (fun c _ => hc c)
      _ = (m*m-1)^(t+1) := by simp [nsmul_eq_mul, cnt, pow_succ, Nat.mul_comm]

theorem first_passage {X : Type*} [PseudoMetricSpace X] (w : ℕ → X)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ)
    (step : ∀ i < n, dist (w (i+1)) (w i) ≤ r)
    (reach : s ≤ dist (w n) (w 0)) :
    ∃ x : X, s ≤ dist x (w 0) ∧ dist x (w 0) ≤ s+r := by
  induction n with
  | zero => exact ⟨w 0, reach, by simpa using add_nonneg hs hr⟩
  | succ n ih =>
    by_cases H : s ≤ dist (w n) (w 0)
    · exact ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) H
    · refine ⟨w (n+1), reach, ?_⟩
      linarith only [lt_of_not_ge H, dist_triangle (w (n+1)) (w n) (w 0),
        step n (Nat.lt_succ_self n)]

theorem chain_barrier {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y)
    (m : ℕ) (hm : 0 < m)
    (gap : ∀ a b h : ℝ, 0 < h →
      ∃ j : Fin m, ¬ ∃ x, GridCell p q (a+(j.val : ℝ)*h) b h x)
    (t K : ℕ) (hK : K = (m*m-1)^t)
    (fit : 4*L*(4*(K : ℝ)+1) < ((m : ℝ)^t)^2)
    (w : ℕ → X) (h : ℝ) (hh : 0 < h) (n : ℕ)
    (step : ∀ i < n, dist (w (i+1)) (w i) ≤ h^2) :
    dist (w n) (w 0) < 4*(K : ℝ)*h^2 := by
  classical
  by_contra! H
  have hit (j : Fin (K+1)) : ∃ x : X,
      4*(j.val : ℝ)*h^2 ≤ dist x (w 0) ∧
        dist x (w 0) ≤ 4*(j.val : ℝ)*h^2 + h^2 := by
    have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    apply first_passage w (sq_nonneg h) (by positivity) n step
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg h)) H
  choose v lb ub using hit
  let s := (m : ℝ)^t*h
  have hs : 0 < s := by dsimp [s]; positivity
  have box (j : Fin (K+1)) : GridCell p q (p (w 0)-s/2) (q (w 0)-s/2) s (v j) := by
    have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have D : dist (v j) (w 0) ≤ (4*(K : ℝ)+1)*h^2 := by
      have T := mul_le_mul_of_nonneg_right hj (sq_nonneg h)
      linarith only [T, ub j]
    have E := (hi (v j) (w 0)).trans (mul_le_mul_of_nonneg_left D hL)
    have F := mul_lt_mul_of_pos_right fit (sq_pos_of_pos hh)
    have bound (z : ℝ) (hz : 4*z^2 < s^2) : -(s/2) < z ∧ z < s/2 := by
      constructor
      · by_contra! hn
        have T := pow_le_pow_left₀ (by positivity : 0 ≤ s/2)
          (show s/2 ≤ -z by linarith only [hn]) 2
        nlinarith only [T,hz]
      · by_contra! hn
        have T := pow_le_pow_left₀ (by positivity : 0 ≤ s/2) hn 2
        nlinarith only [T,hz]
    have P := bound (p (v j)-p (w 0)) (by
      dsimp [s]; nlinarith only [F,E,sq_nonneg (q (v j)-q (w 0))])
    have Q := bound (q (v j)-q (w 0)) (by
      dsimp [s]; nlinarith only [F,E,sq_nonneg (p (v j)-p (w 0))])
    exact ⟨by linarith only [P.1], by linarith only [P.2],
      by linarith only [Q.1], by linarith only [Q.2]⟩
  have forward (i j : Fin (K+1)) (hij : i < j) : 2*h^2 < dist (v i) (v j) := by
    have hij' : (i.val : ℝ)+1 ≤ j.val := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have T := mul_le_mul_of_nonneg_right hij' (sq_nonneg h)
    have U := dist_triangle (v j) (v i) (w 0)
    rw [dist_comm (v j) (v i)] at U
    nlinarith only [T, U, ub i, lb j, sq_pos_of_pos hh]
  have pack := grid_packing p q lo m hm gap v h hh t _ _ Finset.univ
    (fun j _ => box j) (fun i _ j _ hij => by
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact forward i j h'
      · rw [dist_comm]; exact forward j i h')
  simpa [← hK] using pack

end PlanarSquared
```
