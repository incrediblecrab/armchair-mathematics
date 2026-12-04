```lean
namespace PlanarSquared

def InBox {X : Type*} (p q : X → ℝ) (a b h : ℝ) (x : X) : Prop :=
  a ≤ p x ∧ p x < a+h ∧ b ≤ q x ∧ q x < b+h

theorem row_has_gap {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y)
    (n : ℕ) (hn : 5*L+2 ≤ (n : ℝ)) (a b h : ℝ) (hh : 0 < h) :
    ∃ i : Fin (n+1), ¬ ∃ x, InBox p q (a+(i.val : ℝ)*h) b h x := by
  classical
  by_contra H
  have filled (i : Fin (n+1)) : ∃ x, InBox p q (a+(i.val : ℝ)*h) b h x := by
    by_contra hi'
    exact H ⟨i, hi'⟩
  choose v hv using filled
  let w (i : ℕ) := v ⟨min i n, by omega⟩
  have loc (i : ℕ) (hi' : i ≤ n) : InBox p q (a+(i : ℝ)*h) b h (w i) := by
    simpa [w, min_eq_left hi'] using hv ⟨min i n, by omega⟩
  have cap {t B : ℝ} (ht : -B ≤ t) (ht' : t ≤ B) : t^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ B+t by linarith only [ht])]
  have step (i : ℕ) (hi' : i < n) : dist (w (i+1)) (w i) ≤ 5*h^2 := by
    obtain ⟨A,B,C,D⟩ := loc i hi'.le
    obtain ⟨E,F,G,J⟩ := loc (i+1) hi'
    push_cast at E F
    have U := cap (t := p (w (i+1))-p (w i)) (B := 2*h)
      (by linarith only [B,E,hh]) (by linarith only [A,F])
    have V := cap (t := q (w (i+1))-q (w i)) (B := h)
      (by linarith only [D,G]) (by linarith only [C,J])
    linarith only [lo (w (i+1)) (w i), U, V]
  have walk (j : ℕ) (hj : j ≤ n) : dist (w j) (w 0) ≤ (j : ℝ)*(5*h^2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have T := dist_triangle (w (j+1)) (w j) (w 0)
      have I := ih (by omega)
      have S := step j (by omega)
      push_cast
      linarith only [T,I,S]
  obtain ⟨_,B,_,_⟩ := loc 0 (Nat.zero_le n)
  obtain ⟨E,_,_,_⟩ := loc n le_rfl
  simp only [Nat.cast_zero, zero_mul, add_zero] at B
  have Hx : ((n : ℝ)-1)*h ≤ p (w n)-p (w 0) := by linarith only [B,E]
  have H0 : 0 ≤ ((n : ℝ)-1)*h :=
    mul_nonneg (by linarith only [hn,hL]) hh.le
  have lb := pow_le_pow_left₀ H0 Hx 2
  have ub := (hi (w n) (w 0)).trans (mul_le_mul_of_nonneg_left (walk n le_rfl) hL)
  have both : ((n : ℝ)-1)^2*h^2 ≤ (5*L*(n : ℝ))*h^2 := by
    nlinarith only [lb,ub,sq_nonneg (q (w n)-q (w 0))]
  have strict : 5*L*(n : ℝ) < ((n : ℝ)-1)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sub_nonneg.mpr hn)]
  exact (not_lt_of_ge both) (mul_lt_mul_of_pos_right strict (by positivity))

end PlanarSquared
```
