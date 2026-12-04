```lean
set_option pp.explicit true in
#check @feedback_diagonal_expansion

set_option pp.explicit true in
example {ι : Type} [Fintype ι] (f : Cube ι → ℝ) (z : ℝ) :
    (Fintype.card (Cube ι) : ℝ)⁻¹ *
      (∑ x : Cube ι, f x * ∏ i, (sign (x i)*z+1)) =
      ∑ s : Finset ι, fourierCoeff f s * z^s.card := by
  classical
  have h := feedback_diagonal_expansion f z
  unfold average at h
  dsimp only at h
  trace_state
  first
  | exact h
  | congr! 2 <;> first | exact h | apply Subsingleton.elim
  | convert! h using 2 <;> congr! <;> apply Subsingleton.elim

theorem hl_lift_counts (a b c d e : ℤ)
    (u v : Bool)
    (h : let m := 16 - 2*(a+b+c+d+e)
         let k := -2*(4*a+2*b-2*d-4*e)
         let p := -2*(6*a-2*c+6*e)
         let i : ℤ := if u then -1 else 1
         let j : ℤ := if v then -1 else 1
         i*k + j*(m+p) ≤ 16 ∧ i*k + j*(3*m-p) ≤ 48)
    (M H P : ℝ)
    (m0 : 16*M = 1-2*(a:ℝ)+(4-2*b)+(6-2*c)+(4-2*d)+(1-2*e))
    (m1 : 16*H = 4*(1-2*(a:ℝ))+2*(4-2*b)-2*(4-2*d)-4*(1-2*e))
    (m2 : 16*P = 6*(1-2*(a:ℝ))-2*(6-2*c)+6*(1-2*e)) :
    sign u * (2*H) + sign v * (2*M+2*P) ≤ 2 ∧
    sign u * (2*H) + sign v * (3*(2*M)-2*P) ≤ 6 := by
  obtain ⟨s,t⟩ := h
  have sr := (Int.cast_le (R := ℝ)).mpr s
  have tr := (Int.cast_le (R := ℝ)).mpr t
  cases u <;> cases v <;> norm_num [sign] at sr tr ⊢ <;>
    constructor <;> linarith only [m0,m1,m2,sr,tr]
```
