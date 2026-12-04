```lean
abbrev K4V (D : Type) := D × (D × D)
abbrev K4S (D : Type) := (D × D) × (D × D)

def k4ShuffleOn (D : Type) : K4S D ≃ K4S D where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def k4TensorOn {D F : Type} [DecidableEq D] [Zero F] [One F]
    (a b c d : K4V D) : F :=
  if a.1 = b.1 ∧ c.1 = d.1 ∧ k4ShuffleOn D (a.2, b.2) = (c.2, d.2) then 1 else 0

private abbrev k4Box {I J K H F : Type} [Mul F]
    (A : Matrix I J F) (B : Matrix K H F) : Matrix (I × K) (J × H) F :=
  Matrix.kroneckerMap (fun x y : F => x * y) A B

private theorem k4_cap {I J K F : Type} [Fintype J] [Fintype K] [Field F]
    (L : Matrix I K F) (R : Matrix K J F) :
    (L * R).rank ≤ Fintype.card K :=
  (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

private theorem k4_cap_add {I J K H F : Type}
    [Fintype J] [Fintype K] [Fintype H] [Field F]
    (L : Matrix I K F) (R : Matrix K J F)
    (S : Matrix I H F) (T : Matrix H J F) :
    (L * R + S * T).rank ≤ Fintype.card K + Fintype.card H := by
  classical
  simpa only [Matrix.fromCols_mul_fromRows, Fintype.card_sum] using
    k4_cap (Matrix.fromCols L S) (Matrix.fromRows R T)

private theorem k4_shared_small {X F : Type} [Fintype X] [Field F] {s : ℕ}
    (hs : s < Fintype.card X)
    (A₀ A₁ B₀ B₁ : Matrix X X F)
    (L₀ L₁ S : Matrix (X × X) (Fin s) F)
    (R₀ R₁ T : Matrix (Fin s) (X × X) F)
    (h00 : (k4Box A₀ B₀ + L₀ * R₀).rank = Fintype.card X * Fintype.card X)
    (h11 : (k4Box A₁ B₁ + L₁ * R₁).rank = Fintype.card X * Fintype.card X)
    (h01 : k4Box A₀ B₁ = S * T) : False := by
  classical
  have hcap : s * Fintype.card X + s < Fintype.card X * Fintype.card X := calc
    _ < s * Fintype.card X + Fintype.card X := Nat.add_lt_add_left hs _
    _ = (s + 1) * Fintype.card X := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hs
  by_cases hz : ∀ u v, B₁ u v = 0
  · have hb : k4Box A₁ B₁ = 0 := by
      ext ⟨x, u⟩ ⟨y, v⟩
      change A₁ x y * B₁ u v = 0
      rw [hz, mul_zero]
    rw [hb, zero_add] at h11
    have hh := k4_cap L₁ R₁
    rw [h11, Fintype.card_fin] at hh
    omega
  · push Not at hz
    obtain ⟨u, v, hv⟩ := hz
    let U : Matrix X (Fin s) F := fun x k => S (x, u) k
    let V : Matrix (Fin s) X F := fun k y => T k (y, v)
    have hscale : U * V = B₁ u v • A₀ := by
      ext x y
      have hh := congrArg (fun M : Matrix (X × X) (X × X) F => M (x, u) (y, v)) h01
      exact hh.symm.trans (mul_comm (A₀ x y) (B₁ u v))
    let W : Matrix X (Fin s) F := (B₁ u v)⁻¹ • U
    have hA : W * V = A₀ := by
      simp [W, Matrix.smul_mul, hscale, smul_smul, hv]
    have hk : k4Box W (1 : Matrix X X F) * k4Box V B₀ = k4Box A₀ B₀ := by
      simpa only [k4Box, hA, one_mul] using
        (Matrix.mul_kronecker_mul W V (1 : Matrix X X F) B₀).symm
    have hh := k4_cap_add (k4Box W (1 : Matrix X X F)) (k4Box V B₀) L₀ R₀
    rw [hk, h00] at hh
    exact hcap.not_ge (by simpa only [Fintype.card_prod, Fintype.card_fin] using hh)

theorem k4_one_crossed_lower {D F : Type} [Fintype D] [DecidableEq D] [Field F]
    (u v : D) (huv : u ≠ v) {s : ℕ}
    (U V : Fin s → K4V D → K4V D → F) (H K : K4V D → K4V D → F)
    (h : ∀ a b c d : K4V D, k4TensorOn a b c d =
      H a c * K b d + ∑ t, U t a b * V t c d) :
    (Fintype.card D) ^ 2 ≤ s := by
  classical
  by_contra! hsmall
  have hs : s < Fintype.card (D × D) := by
    simpa only [Fintype.card_prod, pow_two] using hsmall
  let A (i : D) : Matrix (D × D) (D × D) F := fun x z => H (i, x) (u, z)
  let B (j : D) : Matrix (D × D) (D × D) F := fun y w => K (j, y) (u, w)
  let L (i j : D) : Matrix (K4S D) (Fin s) F := fun r t => U t (i, r.1) (j, r.2)
  let R : Matrix (Fin s) (K4S D) F := fun t c => V t (u, c.1) (u, c.2)
  let M (i j : D) : Matrix (K4S D) (K4S D) F :=
    fun r c => k4TensorOn (i, r.1) (j, r.2) (u, c.1) (u, c.2)
  have he (i j : D) : k4Box (A i) (B j) + L i j * R = M i j := by
    ext r c
    exact (h (i, r.1) (j, r.2) (u, c.1) (u, c.2)).symm
  have hd (i : D) : (k4Box (A i) (B i) + L i i * R).rank =
      Fintype.card (D × D) * Fintype.card (D × D) := by
    have hm : M i i = (1 : Matrix (K4S D) (K4S D) F).submatrix (k4ShuffleOn D)
        (Equiv.refl (K4S D)) := by
      ext r c
      by_cases hrc : k4ShuffleOn D r = c <;>
        simp [M, k4TensorOn, Matrix.submatrix, Matrix.one_apply, hrc]
    rw [he, hm, Matrix.rank_submatrix, Matrix.rank_one]
    exact Fintype.card_prod _ _
  have hz : M u v = 0 := by
    ext r c
    simp [M, k4TensorOn, huv]
  have hoff : k4Box (A u) (B v) = -(L u v) * R := by
    rw [Matrix.neg_mul]
    simpa using congrArg (fun Z : Matrix (K4S D) (K4S D) F => Z - L u v * R)
      ((he u v).trans hz)
  exact k4_shared_small hs (A u) (A v) (B u) (B v)
    (L u u) (L v v) (-(L u v)) R R R (hd u) (hd v) hoff

theorem k4_binary_no_three_one {F : Type} [Field F]
    (U V : Fin 3 → K4V Bool → K4V Bool → F) (H K : K4V Bool → K4V Bool → F) :
    ¬ ∀ a b c d : K4V Bool, k4TensorOn a b c d =
      H a c * K b d + ∑ t, U t a b * V t c d := by
  intro h
  have hh := k4_one_crossed_lower false true (by decide) U V H K h
  norm_num at hh
```
