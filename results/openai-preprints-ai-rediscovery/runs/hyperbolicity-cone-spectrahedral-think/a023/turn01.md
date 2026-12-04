```lean
namespace GraphSupport

private theorem kernelColumns {ι m n : Type} [Fintype n]
    (H : m → n → MvPolynomial ι ℝ) (S : Finset m) :
    ∃ g : MvPolynomial ι ℝ, g ≠ 0 ∧
      ∃ C : n → n → MvPolynomial ι ℝ,
        (∀ r ∈ S, ∀ j, ∑ k, H r k * C k j = 0) ∧
        ∀ (x : ι → ℝ) (v : n → ℝ),
          (∀ r ∈ S, ∑ k, MvPolynomial.eval x (H r k) * v k = 0) →
          ∀ k, ∑ j, MvPolynomial.eval x (C k j) * v j =
            MvPolynomial.eval x g * v k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, fun k j => if k = j then 1 else 0, by simp, ?_⟩
    intro x v _ k
    simp [apply_ite, ite_mul]
  | @insert i S hi ih =>
    obtain ⟨g, hg, C, hC, hspec⟩ := ih
    let l (j : n) := ∑ k, H i k * C k j
    by_cases hz : ∀ j, l j = 0
    · refine ⟨g, hg, C, ?_, ?_⟩
      · intro r hr j
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact hz j
        · exact hC r hr j
      · intro x v hv
        exact hspec x v (fun r hr => hv r (Finset.mem_insert_of_mem hr))
    · obtain ⟨p, hp⟩ := not_forall.mp hz
      let C' (k j : n) := l p * C k j - l j * C k p
      refine ⟨l p * g, mul_ne_zero hp hg, C', ?_, ?_⟩
      · have row (r : m) (j : n) :
            ∑ k, H r k * C' k j =
              l p * (∑ k, H r k * C k j) - l j * (∑ k, H r k * C k p) := by
          simp only [C', Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        intro r hr j
        rw [row]
        rcases Finset.mem_insert.mp hr with rfl | hr
        · change l p * l j - l j * l p = 0
          ring
        · simp only [hC r hr, mul_zero, sub_self]
      · intro x v hv k
        have hbase := hspec x v (fun r hr => hv r (Finset.mem_insert_of_mem hr))
        have hlin : (∑ j, MvPolynomial.eval x (l j) * v j) = 0 := by
          calc
            _ = ∑ t, MvPolynomial.eval x (H i t) *
                  (∑ j, MvPolynomial.eval x (C t j) * v j) := by
                simp only [l, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                rw [Finset.sum_comm]
            _ = MvPolynomial.eval x g *
                  (∑ t, MvPolynomial.eval x (H i t) * v t) := by
                simp only [hbase, Finset.mul_sum]
                exact Finset.sum_congr rfl fun t _ => by ring
            _ = 0 := by rw [hv i (Finset.mem_insert_self i S), mul_zero]
        calc
          _ = MvPolynomial.eval x (l p) *
                (∑ j, MvPolynomial.eval x (C k j) * v j) -
              MvPolynomial.eval x (C k p) *
                (∑ j, MvPolynomial.eval x (l j) * v j) := by
              simp only [C', map_sub, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [hbase k, hlin, map_mul]; ring

private theorem liftActiveKernel {ι m n : Type} [Fintype m] [Fintype n]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (H : m → n → MvPolynomial ι ℝ) (Good : (ι → ℝ) → (n → ℝ) → Prop)
    (h : ∀ x ∈ Set.univ.pi s, ∃ v, Good x v ∧
      ∀ r, ∑ k, MvPolynomial.eval x (H r k) * v k = 0) :
    ∃ u : n → MvPolynomial ι ℝ, (∀ r, ∑ k, H r k * u k = 0) ∧
      ∃ x ∈ Set.univ.pi s, Good x (fun k => MvPolynomial.eval x (u k)) := by
  classical
  obtain ⟨g, hg, C, hC, hspec⟩ := kernelColumns H Finset.univ
  obtain ⟨x, hx, hn⟩ : ∃ x ∈ Set.univ.pi s, MvPolynomial.eval x g ≠ 0 := by
    by_contra! hh
    apply hg
    apply MvPolynomial.funext_set s hs
    intro x hx
    simpa using hh x hx
  obtain ⟨v, hgood, hv⟩ := h x hx
  have hfix := hspec x v (fun r _ => hv r)
  let c (j : n) : MvPolynomial ι ℝ := MvPolynomial.C (v j / MvPolynomial.eval x g)
  let u (k : n) := ∑ j, C k j * c j
  refine ⟨u, ?_, x, hx, ?_⟩
  · intro r
    calc
      _ = ∑ j, (∑ k, H r k * C k j) * c j := by
        simp only [u, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hC r (Finset.mem_univ r)]
  · have hu (k : n) : MvPolynomial.eval x (u k) = v k := by
      calc
        _ = (∑ j, MvPolynomial.eval x (C k j) * v j) / MvPolynomial.eval x g := by
          simp only [u, c, map_sum, map_mul, MvPolynomial.eval_C, div_eq_mul_inv,
            Finset.sum_mul, mul_assoc]
        _ = v k := by rw [hfix k]; field_simp [hn]
    simpa only [hu] using hgood

private theorem expandRow {ι n : Type} [Fintype ι] [Fintype n]
    (b a : ℝ) (x : ι → ℝ) (d : n → ℝ) (M : ι → n → ℝ) (v : n → ℝ) :
    (∑ j, (b * d j - a * ∑ i, x i * M i j) * v j) =
      b * (∑ j, d j * v j) - a * ∑ i, x i * ∑ j, M i j * v j := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm]

private theorem gramTest {n : Type} [Fintype n] (T : Matrix n n ℝ) (v w : n → ℝ) :
    (∑ r, ((T.transpose * T).mulVec v) r * w r) =
      ∑ k, (T.mulVec v) k * (T.mulVec w) k := by
  have hr (r : n) : ((T.transpose * T).mulVec v) r = ∑ k, T k r * (T.mulVec v) k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  simp only [hr, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ r, T k r * (T.mulVec v) k * w r) = (T.mulVec v) k * ∑ r, T k r * w r
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- On a rational boundary graph, active null vectors of a Gram pencil force a
global two-point polynomial identity. The conclusion mentions no pencil and
does not require the generic boundary kernel to have dimension one. -/
theorem graph_patch_polynomial_gram_obstruction {ι n : Type} [Fintype ι] [Fintype n]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite) (a b : MvPolynomial ι ℝ)
    (D : Matrix n n ℝ) (B : ι → Matrix n n ℝ)
    (h : ∀ x ∈ Set.univ.pi s, ∃ v : n → ℝ, D.mulVec v ≠ 0 ∧
      ∀ r, MvPolynomial.eval x b * ((D.transpose * D).mulVec v) r =
        MvPolynomial.eval x a * ∑ i, x i * (((B i).transpose * B i).mulVec v) r) :
    ∃ (q : n → MvPolynomial ι ℝ) (Q : ι → n → MvPolynomial ι ℝ),
      (∃ x ∈ Set.univ.pi s, ∃ k, MvPolynomial.eval x (q k) ≠ 0) ∧
      ∀ x y : ι → ℝ,
        MvPolynomial.eval x b * (∑ k, MvPolynomial.eval x (q k) * MvPolynomial.eval y (q k)) =
        MvPolynomial.eval x a * ∑ i, x i *
          ∑ k, MvPolynomial.eval x (Q i k) * MvPolynomial.eval y (Q i k) := by
  classical
  let d := D.transpose * D
  let M (i : ι) := (B i).transpose * B i
  let H (r j : n) : MvPolynomial ι ℝ :=
    b * MvPolynomial.C (d r j) - a * ∑ i, MvPolynomial.X i * MvPolynomial.C (M i r j)
  have he (x : ι → ℝ) (r j : n) : MvPolynomial.eval x (H r j) =
      MvPolynomial.eval x b * d r j - MvPolynomial.eval x a * ∑ i, x i * M i r j := by
    simp [H]
  have hlin (x : ι → ℝ) (v : n → ℝ) (r : n) :
      (∑ j, MvPolynomial.eval x (H r j) * v j) =
        MvPolynomial.eval x b * (d.mulVec v) r -
        MvPolynomial.eval x a * ∑ i, x i * ((M i).mulVec v) r := by
    simp only [he]
    exact expandRow _ _ x (d r) (fun i => M i r) v
  obtain ⟨u, hU, x₀, hx₀, hactive⟩ :=
    liftActiveKernel s hs H (fun _ v => D.mulVec v ≠ 0) (by
      intro x hx
      obtain ⟨v, hv, hrow⟩ := h x hx
      exact ⟨v, hv, fun r => (hlin x v r).trans (sub_eq_zero.mpr (hrow r))⟩)
  let V (x : ι → ℝ) (j : n) := MvPolynomial.eval x (u j)
  let feature (T : Matrix n n ℝ) (k : n) := ∑ j, MvPolynomial.C (T k j) * u j
  have evF (T : Matrix n n ℝ) (x : ι → ℝ) (k : n) :
      MvPolynomial.eval x (feature T k) = (T.mulVec (V x)) k := by
    simp [feature, V, Matrix.mulVec, dotProduct]
  refine ⟨feature D, fun i => feature (B i), ⟨x₀, hx₀, ?_⟩, ?_⟩
  · by_contra! hz
    apply hactive
    funext k
    exact (evF D x₀ k).symm.trans (hz k)
  · intro x y
    simp only [evF, ← gramTest]
    apply sub_eq_zero.mp
    rw [← expandRow (MvPolynomial.eval x b) (MvPolynomial.eval x a) x
      (d.mulVec (V x)) (fun i => (M i).mulVec (V x)) (V y)]
    apply Finset.sum_eq_zero
    intro r _
    have hz : (∑ j, MvPolynomial.eval x (H r j) * V x j) = 0 := by
      simpa only [map_sum, map_mul, map_zero, V] using congrArg (MvPolynomial.eval x) (hU r)
    rw [hlin] at hz
    rw [hz, zero_mul]

end GraphSupport
```
