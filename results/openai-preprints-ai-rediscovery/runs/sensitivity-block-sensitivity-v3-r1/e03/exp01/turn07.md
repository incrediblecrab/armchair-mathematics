```lean
namespace FracPack

theorem repeated_load {I : Type} {b : ℕ} (A : Fin b → Finset I)
    (t : ℕ) (i : I) :
    Fintype.card {j : Fin (b*t) // i ∈ A (finProdFinEquiv.symm j).1} =
      Fintype.card {j : Fin b // i ∈ A j} * t := by
  classical
  let e : Fin b × Fin t ≃ Fin (b*t) := finProdFinEquiv
  let E : {j : Fin (b*t) // i ∈ A (e.symm j).1} ≃
      {j : Fin b // i ∈ A j} × Fin t :=
    { toFun := fun j => (⟨(e.symm j.val).1,j.property⟩,(e.symm j.val).2)
      invFun := fun p => ⟨e (p.1.val,p.2),by simpa using p.1.property⟩
      left_inv := by
        intro j
        apply Subtype.ext
        simp
      right_inv := by
        rintro ⟨⟨j,hj⟩,l⟩
        apply Prod.ext
        · apply Subtype.ext
          simp
        · simp }
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr E

theorem integer_amplification {b d s : ℕ} (hd : 0 < d) (hb : d*s^2 < b)
    (reach : ℕ → ℕ → Prop) (start : ∀ m, reach m m)
    (step : ∀ v m, reach v m → reach (s*v) (b*(m/d))) (C : ℝ) :
    ∃ v m : ℕ, reach v m ∧ C*(v:ℝ)^2 < (m:ℝ) := by
  by_cases hs : s = 0
  · subst s
    have hb' : 0 < b := by simpa using hb
    have h := step d d (start d)
    refine ⟨0,b,by simpa [Nat.div_self hd] using h,?_⟩
    simpa using (show (0:ℝ) < (b:ℝ) by exact_mod_cast hb')
  have hs' : 0 < s := Nat.pos_of_ne_zero hs
  let R := s^2
  let A := d*R+1
  let M := d*A
  have hb' : d*R+1 ≤ b := hb
  have growth (k : ℕ) :
      d * (R^(k+1) * (A+(k+1))) ≤ b * (R^k * (A+k)) := by
    have hk : d*R ≤ A+k := by dsimp [A]; omega
    calc
      _ = R^k * ((d*R)*(A+k) + d*R) := by rw [pow_succ]; ring
      _ ≤ R^k * ((d*R)*(A+k) + (A+k)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)
      _ = (d*R+1) * (R^k * (A+k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb'
  have iter (k : ℕ) : ∃ m, reach (s^k*M) m ∧ d*(R^k*(A+k)) ≤ m := by
    induction k with
    | zero =>
      exact ⟨M,by simpa using start M,by simp [M]⟩
    | succ k ih =>
      obtain ⟨m,hr,hm⟩ := ih
      have hq : R^k*(A+k) ≤ m/d :=
        (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm d] using hm)
      refine ⟨b*(m/d),?_,(growth k).trans (Nat.mul_le_mul_left b hq)⟩
      simpa only [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
        step _ _ hr
  obtain ⟨k,hk⟩ := exists_nat_gt (C*(M:ℝ)^2)
  obtain ⟨m,hr,hm⟩ := iter k
  have small : R^k*k ≤ m := by
    apply le_trans _ hm
    calc
      R^k*k ≤ R^k*(A+k) := Nat.mul_le_mul_left _ (by omega)
      _ = 1*(R^k*(A+k)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  refine ⟨s^k*M,m,hr,?_⟩
  have hpos : 0 < (s:ℝ) := by exact_mod_cast hs'
  have hpow : ((s:ℝ)^k)^2 = ((s:ℝ)^2)^k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  calc
    C * ((s^k*M:ℕ):ℝ)^2 = ((s:ℝ)^2)^k * (C*(M:ℝ)^2) := by
      push_cast
      rw [mul_pow,hpow]
      ring
    _ < ((s:ℝ)^2)^k * (k:ℝ) := mul_lt_mul_of_pos_left hk (by positivity)
    _ ≤ (m:ℝ) := by dsimp [R] at small; exact_mod_cast small

end FracPack
```
