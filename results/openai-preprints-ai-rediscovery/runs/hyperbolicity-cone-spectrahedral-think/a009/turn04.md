```lean
private theorem graph_contract_columns {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℝ) (v : J → ℝ) (M : I → J → ℝ) :
    (∑ j, (∑ k, a k * M k j) * v j) =
      ∑ k, a k * (∑ j, M k j * v j) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem graph_kernel_clearing_projection {R I J : Type} [CommRing R] [IsDomain R]
    [Fintype J] (L : I → J → R) (s : Finset I) :
    ∃ d : R, d ≠ 0 ∧ ∃ U : Matrix J J R,
      (∀ i ∈ s, ∀ j, (∑ k, L i k * U k j) = 0) ∧
      ∀ (f : R →+* ℝ) (v : J → ℝ),
        (∀ i ∈ s, (∑ j, f (L i j) * v j) = 0) →
        ∀ k, (∑ j, f (U k j) * v j) = f d * v k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, (fun k j => if j = k then 1 else 0), by simp, ?_⟩
    intro f v _ k
    change (∑ j, f (if j = k then 1 else 0) * v j) = f 1 * v k
    simp [apply_ite, ite_mul]
  | @insert i s hi ih =>
    obtain ⟨d, hd, U, hU, hfix⟩ := ih
    let c (j : J) := ∑ k, L i k * U k j
    by_cases hz : ∀ j, c j = 0
    · refine ⟨d, hd, U, ?_, ?_⟩
      · intro t ht j
        rcases Finset.mem_insert.mp ht with h | h
        · subst t
          exact hz j
        · exact hU t h j
      · intro f v hv
        exact hfix f v (fun t ht => hv t (Finset.mem_insert_of_mem ht))
    · push_neg at hz
      obtain ⟨l, hl⟩ := hz
      let V : Matrix J J R := fun k j => c l * U k j - c j * U k l
      have cut (a : J → R) (j : J) :
          (∑ k, a k * V k j) =
            c l * (∑ k, a k * U k j) - c j * (∑ k, a k * U k l) := by
        simp only [V, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      refine ⟨c l * d, mul_ne_zero hl hd, V, ?_, ?_⟩
      · intro t ht j
        rw [cut]
        rcases Finset.mem_insert.mp ht with h | h
        · subst t
          change c l * c j - c j * c l = 0
          ring
        · rw [hU t h j, hU t h l]
          ring
      · intro f v hv k
        have hprev := hfix f v (fun t ht => hv t (Finset.mem_insert_of_mem ht))
        have hc : (∑ j, f (c j) * v j) = 0 := calc
          (∑ j, f (c j) * v j) =
              ∑ t, f (L i t) * (∑ j, f (U t j) * v j) := by
                simpa only [c, map_sum, map_mul] using
                  graph_contract_columns (fun t => f (L i t)) v (fun t j => f (U t j))
          _ = f d * (∑ t, f (L i t) * v t) := by
                simp only [hprev, Finset.mul_sum]
                exact Finset.sum_congr rfl (fun t _ => by ring)
          _ = 0 := by rw [hv i (Finset.mem_insert_self i s), mul_zero]
        calc
          (∑ j, f (V k j) * v j) =
              f (c l) * (∑ j, f (U k j) * v j) -
                f (U k l) * (∑ j, f (c j) * v j) := by
                  simp only [V, map_sub, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl (fun j _ => by ring)
          _ = f (c l * d) * v k := by rw [hprev k, hc, map_mul]; ring

set_option maxHeartbeats 1500000 in
theorem graph_patch_uniform_boundary_sos {σ J : Type} [Fintype J]
    (s : σ → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (L : Matrix J J (MvPolynomial σ ℝ)) (Z : Matrix J J ℝ)
    (hmark : ∀ x ∈ Set.univ.pi s, ∃ v : J → ℝ,
      (L.map (MvPolynomial.eval x)).mulVec v = 0 ∧ Z.mulVec v ≠ 0) :
    ∃ U : Matrix J J (MvPolynomial σ ℝ), L * U = 0 ∧
      let E (B : Matrix J J ℝ) : MvPolynomial σ ℝ :=
        ∑ l, ∑ j, (∑ k, MvPolynomial.C (B j k) * U k l) ^ 2
      E Z ≠ 0 ∧ ∀ (B : Matrix J J ℝ) (x : σ → ℝ) (t : ℝ),
        (∀ v : J → ℝ, (L.map (MvPolynomial.eval x)).mulVec v = 0 →
          (∑ j, (B.mulVec v j) ^ 2) = t * ∑ j, (Z.mulVec v j) ^ 2) →
        MvPolynomial.eval x (E B) = t * MvPolynomial.eval x (E Z) := by
  classical
  obtain ⟨d, hd, U, hU, hfix⟩ :=
    graph_kernel_clearing_projection (fun i k => L i k) (Finset.univ : Finset J)
  refine ⟨U, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    exact hU i (Finset.mem_univ i) j
  let col (x : σ → ℝ) (l k : J) := MvPolynomial.eval x (U k l)
  let E (B : Matrix J J ℝ) : MvPolynomial σ ℝ :=
    ∑ l, ∑ j, (∑ k, MvPolynomial.C (B j k) * U k l) ^ 2
  change E Z ≠ 0 ∧ _
  have ker (x : σ → ℝ) (l : J) :
      (L.map (MvPolynomial.eval x)).mulVec (col x l) = 0 := by
    funext i
    change (∑ k, MvPolynomial.eval x (L i k) * MvPolynomial.eval x (U k l)) = 0
    simpa only [map_sum, map_mul, map_zero] using
      congrArg (MvPolynomial.eval x) (hU i (Finset.mem_univ i) l)
  have eeval (B : Matrix J J ℝ) (x : σ → ℝ) :
      MvPolynomial.eval x (E B) = ∑ l, ∑ j, (B.mulVec (col x l) j) ^ 2 := by
    simp [E, col, Matrix.mulVec, dotProduct]
  constructor
  · intro hzero
    obtain ⟨x, hx, hdx⟩ : ∃ x ∈ Set.univ.pi s, MvPolynomial.eval x d ≠ 0 := by
      by_contra! hh
      apply hd
      apply MvPolynomial.funext_set s hs
      intro y hy
      simpa only [map_zero] using hh y hy
    obtain ⟨v, hv, hZv⟩ := hmark x hx
    have fixv := hfix (MvPolynomial.eval x) v
      (fun i _ => (show (∑ j, MvPolynomial.eval x (L i j) * v j) = 0 from congrFun hv i))
    have hsum : (∑ l, ∑ j, (Z.mulVec (col x l) j) ^ 2) = 0 := by
      rw [← eeval, hzero, map_zero]
    have hz (l j : J) : Z.mulVec (col x l) j = 0 := by
      have nn (a : J) : 0 ≤ ∑ k : J, (Z.mulVec (col x a) k) ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg _)
      have hsq : (Z.mulVec (col x l) j) ^ 2 ≤ 0 := calc
        _ ≤ ∑ k, (Z.mulVec (col x l) k) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ a, ∑ k, (Z.mulVec (col x a) k) ^ 2 :=
          Finset.single_le_sum (fun a _ => nn a) (Finset.mem_univ l)
        _ = 0 := hsum
      have he := le_antisymm hsq (sq_nonneg _)
      rw [pow_two, mul_eq_zero] at he
      exact he.elim id id
    apply hZv
    funext j
    have he : (∑ l, Z.mulVec (col x l) j * v l) =
        MvPolynomial.eval x d * Z.mulVec v j := calc
      _ = ∑ k, Z j k * (∑ l, MvPolynomial.eval x (U k l) * v l) :=
        graph_contract_columns (Z j) v (fun k l => MvPolynomial.eval x (U k l))
      _ = _ := by
        simp only [fixv, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    have hm : MvPolynomial.eval x d * Z.mulVec v j = 0 := by
      simpa [hz] using he.symm
    exact (mul_eq_zero.mp hm).resolve_left hdx
  · intro B x t ht
    change MvPolynomial.eval x (E B) = t * MvPolynomial.eval x (E Z)
    rw [eeval B x, eeval Z x, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => ht (col x l) (ker x l))

noncomputable def graphMarkedGramMatrix {σ J : Type} [Fintype σ] [Fintype J]
    (a b : MvPolynomial σ ℝ) (B : σ → Matrix J J ℝ) (Z : Matrix J J ℝ) :
    Matrix J J (MvPolynomial σ ℝ) := fun j k =>
  a * (∑ i, MvPolynomial.X i * MvPolynomial.C (∑ r, B i r j * B i r k)) -
    b * MvPolynomial.C (∑ r, Z r j * Z r k)

set_option maxHeartbeats 2000000 in
theorem graph_patch_polarized_gram_identity {σ J : Type} [Fintype σ] [Fintype J]
    (s : σ → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial σ ℝ) (B : σ → Matrix J J ℝ) (Z : Matrix J J ℝ)
    (hmark : ∀ x ∈ Set.univ.pi s, ∃ v : J → ℝ,
      ((graphMarkedGramMatrix a b B Z).map (MvPolynomial.eval x)).mulVec v = 0 ∧
        Z.mulVec v ≠ 0) :
    ∃ (H : J → MvPolynomial σ ℝ) (G : σ → J → MvPolynomial σ ℝ),
      (∃ j, H j ≠ 0) ∧ ∀ x y : σ → ℝ,
        (MvPolynomial.eval x b * MvPolynomial.eval y a -
          MvPolynomial.eval x a * MvPolynomial.eval y b) *
          (∑ j, MvPolynomial.eval x (H j) * MvPolynomial.eval y (H j)) =
        ∑ i, (x i - y i) *
          ∑ j, MvPolynomial.eval x (G i j) * MvPolynomial.eval y (G i j) := by
  classical
  obtain ⟨U, hU, hE⟩ :=
    graph_patch_uniform_boundary_sos s hs (graphMarkedGramMatrix a b B Z) Z hmark
  let image (D : Matrix J J ℝ) (l j : J) : MvPolynomial σ ℝ :=
    ∑ k, MvPolynomial.C (D j k) * U k l
  have hNZ : (∑ l, ∑ j, (image Z l j) ^ 2) ≠ 0 := hE.1
  obtain ⟨l, j₀, hj₀⟩ : ∃ l j, image Z l j ≠ 0 := by
    by_contra! hh
    exact hNZ (by simp [hh])
  let u (x : σ → ℝ) (k : J) := MvPolynomial.eval x (U k l)
  let gram (D : Matrix J J ℝ) (j k : J) := ∑ r, D r j * D r k
  let pair (D : Matrix J J ℝ) (x y : σ → ℝ) :=
    ∑ r, D.mulVec (u x) r * D.mulVec (u y) r
  have image_eval (D : Matrix J J ℝ) (j : J) (x : σ → ℝ) :
      MvPolynomial.eval x (image D l j) = D.mulVec (u x) j := by
    simp [image, u, Matrix.mulVec, dotProduct]
  have subaction (c d : ℝ) (p q v : J → ℝ) :
      (∑ k, (c * p k - d * q k) * v k) =
        c * (∑ k, p k * v k) - d * (∑ k, q k * v k) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have row (x : σ → ℝ) (j : J) :
      MvPolynomial.eval x a * (∑ i, x i * ∑ k, gram (B i) j k * u x k) =
        MvPolynomial.eval x b * (∑ k, gram Z j k * u x k) := by
    have e : (∑ k, (MvPolynomial.eval x a * (∑ i, x i * gram (B i) j k) -
        MvPolynomial.eval x b * gram Z j k) * u x k) = 0 := by
      simpa [Matrix.mul_apply, graphMarkedGramMatrix, gram, u] using
        congrArg (MvPolynomial.eval x) (congrFun (congrFun hU j) l)
    rw [subaction, graph_contract_columns x (u x) (fun i k => gram (B i) j k),
      sub_eq_zero] at e
    exact e
  have action (D : Matrix J J ℝ) (v : J → ℝ) (j : J) :
      (∑ k, gram D j k * v k) = ∑ r, D.mulVec v r * D r j := by
    calc
      _ = ∑ r, D r j * D.mulVec v r :=
        graph_contract_columns (fun r => D r j) v (fun r k => D r k)
      _ = _ := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have paired (D : Matrix J J ℝ) (v w : J → ℝ) :
      (∑ j, (∑ k, gram D j k * v k) * w j) = ∑ r, D.mulVec v r * D.mulVec w r := by
    simp_rw [action]
    exact graph_contract_columns (D.mulVec v) w (fun r j => D r j)
  have outscalar (c : ℝ) (f w : J → ℝ) :
      (∑ j, (c * f j) * w j) = c * (∑ j, f j * w j) := by
    simp only [Finset.mul_sum, mul_assoc]
  have rowsum (x y : σ → ℝ) :
      MvPolynomial.eval x a * (∑ i, x i * pair (B i) x y) =
        MvPolynomial.eval x b * pair Z x y := by
    have e : (∑ j, (MvPolynomial.eval x a *
        (∑ i, x i * ∑ k, gram (B i) j k * u x k)) * u y j) =
        ∑ j, (MvPolynomial.eval x b * (∑ k, gram Z j k * u x k)) * u y j :=
      Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => t * u y j) (row x j))
    simpa only [outscalar, graph_contract_columns x (u y)
      (fun i j => ∑ k, gram (B i) j k * u x k), paired, pair] using e
  refine ⟨image Z l, fun i j => a * image (B i) l j, ⟨j₀, hj₀⟩, ?_⟩
  intro x y
  have gg (i : σ) :
      (∑ j, MvPolynomial.eval x (a * image (B i) l j) *
        MvPolynomial.eval y (a * image (B i) l j)) =
        (MvPolynomial.eval x a * MvPolynomial.eval y a) * pair (B i) x y := by
    simp only [map_mul, image_eval, pair, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [gg, image_eval]
  change (_ - _) * pair Z x y =
    ∑ i, (x i - y i) * ((MvPolynomial.eval x a * MvPolynomial.eval y a) * pair (B i) x y)
  have sw (D : Matrix J J ℝ) : pair D y x = pair D x y :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have ey := rowsum y x
  simp only [sw] at ey
  calc
    _ = MvPolynomial.eval y a * (MvPolynomial.eval x b * pair Z x y) -
        MvPolynomial.eval x a * (MvPolynomial.eval y b * pair Z x y) := by ring
    _ = _ := by
      rw [← rowsum x y, ← ey]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
```
