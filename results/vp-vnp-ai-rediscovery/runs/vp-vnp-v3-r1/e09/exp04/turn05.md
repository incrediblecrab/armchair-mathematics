```lean
abbrev K4Pair := Bool × Bool
abbrev K4Side := K4Pair × K4Pair
abbrev K4Vertex := Bool × K4Pair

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

private theorem k4_shared_blocks_impossible {F : Type} [Field F]
    (A₀ A₁ B₀ B₁ : Matrix K4Pair K4Pair F)
    (L₀ L₁ S : Matrix K4Side (Fin 3) F)
    (R₀ R₁ T : Matrix (Fin 3) K4Side F)
    (h00 : (k4Box A₀ B₀ + L₀ * R₀).rank = 16)
    (h11 : (k4Box A₁ B₁ + L₁ * R₁).rank = 16)
    (h01 : k4Box A₀ B₁ = S * T) : False := by
  classical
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
    let U : Matrix K4Pair (Fin 3) F := fun x k => S (x,u) k
    let V : Matrix (Fin 3) K4Pair F := fun k y => T k (y,v)
    have hscale : U * V = B₁ u v • A₀ := by
      ext x y
      have hh := congrArg (fun M : Matrix K4Side K4Side F => M (x,u) (y,v)) h01
      exact hh.symm.trans (mul_comm (A₀ x y) (B₁ u v))
    let W : Matrix K4Pair (Fin 3) F := (B₁ u v)⁻¹ • U
    have hA : W * V = A₀ := by
      simp [W, Matrix.smul_mul, hscale, smul_smul, hv]
    have hk : k4Box W (1 : Matrix K4Pair K4Pair F) * k4Box V B₀ =
        k4Box A₀ B₀ := by
      simpa only [k4Box, hA, one_mul] using
        (Matrix.mul_kronecker_mul W V (1 : Matrix K4Pair K4Pair F) B₀).symm
    have hh := k4_cap_add (k4Box W (1 : Matrix K4Pair K4Pair F))
      (k4Box V B₀) L₀ R₀
    rw [hk, h00] at hh
    norm_num [K4Pair, Fintype.card_prod] at hh

def k4Shuffle : K4Side ≃ K4Side where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def k4Binary {F : Type} [Zero F] [One F] (a b c d : K4Vertex) : F :=
  if a.1 = b.1 ∧ c.1 = d.1 ∧ k4Shuffle (a.2,b.2) = (c.2,d.2) then 1 else 0

theorem k4_no_three_one {F : Type} [Field F]
    (U V : Fin 3 → K4Vertex → K4Vertex → F)
    (H K : K4Vertex → K4Vertex → F) :
    ¬ ∀ a b c d : K4Vertex, k4Binary a b c d =
      H a c * K b d + ∑ t, U t a b * V t c d := by
  classical
  intro h
  let A (i : Bool) : Matrix K4Pair K4Pair F := fun x z => H (i,x) (false,z)
  let B (j : Bool) : Matrix K4Pair K4Pair F := fun y w => K (j,y) (false,w)
  let L (i j : Bool) : Matrix K4Side (Fin 3) F :=
    fun r t => U t (i,r.1) (j,r.2)
  let R : Matrix (Fin 3) K4Side F := fun t c => V t (false,c.1) (false,c.2)
  let M (i j : Bool) : Matrix K4Side K4Side F :=
    fun r c => k4Binary (i,r.1) (j,r.2) (false,c.1) (false,c.2)
  have he (i j : Bool) : k4Box (A i) (B j) + L i j * R = M i j := by
    ext r c
    exact (h (i,r.1) (j,r.2) (false,c.1) (false,c.2)).symm
  have hd (i : Bool) : (k4Box (A i) (B i) + L i i * R).rank = 16 := by
    have hm : M i i = (1 : Matrix K4Side K4Side F).submatrix k4Shuffle
        (Equiv.refl K4Side) := by
      ext r c
      by_cases hrc : k4Shuffle r = c <;>
        simp [M, k4Binary, Matrix.submatrix, Matrix.one_apply, hrc]
    rw [he, hm, Matrix.rank_submatrix, Matrix.rank_one]
    norm_num [K4Side, K4Pair, Fintype.card_prod]
  have hz : M false true = 0 := by
    ext r c
    simp [M, k4Binary]
  have hneg : -(L false true) * R = -(L false true * R) := by
    first
    | exact Matrix.neg_mul _ _
    | ext r c; simp [Matrix.mul_apply, Finset.sum_neg_distrib]
  have hoff : k4Box (A false) (B true) = -(L false true) * R := by
    rw [hneg]
    simpa using congrArg (fun Z : Matrix K4Side K4Side F => Z - L false true * R)
      ((he false true).trans hz)
  exact k4_shared_blocks_impossible (A false) (A true) (B false) (B true)
    (L false false) (L true true) (-(L false true)) R R R (hd false) (hd true) hoff
```
