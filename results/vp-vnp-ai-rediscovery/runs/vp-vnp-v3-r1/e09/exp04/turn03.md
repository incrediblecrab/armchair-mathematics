```lean
abbrev K4Pair := Bool × Bool
abbrev K4Side := K4Pair × K4Pair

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

theorem k4_shared_blocks_impossible {F : Type} [Field F]
    (A₀ A₁ B₀ B₁ : Matrix K4Pair K4Pair F)
    (L₀ L₁ S : Matrix K4Side (Fin 3) F)
    (R₀ R₁ T : Matrix (Fin 3) K4Side F)
    (h00 : (A₀.kronecker B₀ + L₀ * R₀).rank = 16)
    (h11 : (A₁.kronecker B₁ + L₁ * R₁).rank = 16)
    (h01 : A₀.kronecker B₁ = S * T) : False := by
  classical
  by_cases hz : ∀ u v, B₁ u v = 0
  · have hb : B₁ = 0 := by ext u v; exact hz u v
    rw [hb, Matrix.kronecker_zero, zero_add] at h11
    have hh := k4_cap L₁ R₁
    rw [h11, Fintype.card_fin] at hh
    omega
  · push Not at hz
    obtain ⟨u, v, hv⟩ := hz
    let U : Matrix K4Pair (Fin 3) F := fun x k => S (x,u) k
    let V : Matrix (Fin 3) K4Pair F := fun k y => T k (y,v)
    have hscale : U * V = B₁ u v • A₀ := by
      ext x y
      have hh := congrArg (fun M : Matrix K4Side K4Side F => M (x,u) (y,v)) h01
      exact hh.symm.trans (mul_comm (A₀ x y) (B₁ u v))
    let W : Matrix K4Pair (Fin 3) F := (B₁ u v)⁻¹ • U
    have hA : W * V = A₀ := by
      simp [W, Matrix.smul_mul, hscale, smul_smul, hv]
    have hk : W.kronecker (1 : Matrix K4Pair K4Pair F) * V.kronecker B₀ =
        A₀.kronecker B₀ := by
      simpa only [hA, one_mul] using
        (Matrix.mul_kronecker_mul W V (1 : Matrix K4Pair K4Pair F) B₀).symm
    have hh := k4_cap_add (W.kronecker (1 : Matrix K4Pair K4Pair F))
      (V.kronecker B₀) L₀ R₀
    rw [hk, h00] at hh
    norm_num [K4Pair, Fintype.card_prod] at hh
```
