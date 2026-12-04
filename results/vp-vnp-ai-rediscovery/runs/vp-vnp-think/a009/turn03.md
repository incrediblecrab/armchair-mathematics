```lean
private def cubeBit (b : Bool) : ℚ := if b then 1 else 0

def sparseCubeNode : Option Bool → ℚ
  | none => 1 / 2
  | some b => cubeBit b

private def cubeWeight : Bool → Option Bool → ℚ
  | false, none => 2
  | false, some _ => 0
  | true, none => -2
  | true, some _ => 1

private def cubeMasks (r k : ℕ) : Finset (Fin r → Bool) :=
  Finset.univ.filter fun u => (Finset.univ.filter fun i => u i = true).card ≤ k

def sparseCubeGrid (r k : ℕ) : Finset (Fin r → Option Bool) :=
  Finset.univ.filter fun z => (Finset.univ.filter fun i => z i ≠ none).card ≤ k

def sparseCubeWeight {r : ℕ} (k : ℕ) (z : Fin r → Option Bool) : ℚ :=
  ∑ u ∈ cubeMasks r k, ∏ i, cubeWeight (u i) (z i)

private def cubeAxis (n : ℕ) (u : Bool) : ℚ :=
  ∑ z : Option Bool, cubeWeight u z * sparseCubeNode z ^ n

private theorem cubeAxis_sum (n : ℕ) :
    (∑ u : Bool, cubeAxis n u) = ∑ b : Bool, cubeBit b ^ n := by
  simp [cubeAxis, Fintype.sum_option, Fintype.sum_bool, cubeWeight, sparseCubeNode, cubeBit] <;>
    ring

private theorem cubeAxis_affine (n : ℕ) (hn : n ≤ 1) : cubeAxis n true = 0 := by
  interval_cases n <;>
    norm_num [cubeAxis, Fintype.sum_option, Fintype.sum_bool, cubeWeight, sparseCubeNode, cubeBit]

private theorem sparseCubeWeight_outside {r k : ℕ} (z : Fin r → Option Bool)
    (hz : z ∉ sparseCubeGrid r k) : sparseCubeWeight k z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro u hu
  have hex : ∃ i, z i ≠ none ∧ u i = false := by
    by_contra hn
    have sub : (Finset.univ.filter fun i => z i ≠ none) ⊆
        (Finset.univ.filter fun i => u i = true) := by
      intro i hi
      have hzi := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hb : u i with
      | false => exact (hn ⟨i, hzi, hb⟩).elim
      | true => rfl
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.card_le_card sub).trans (Finset.mem_filter.mp hu).2⟩)
  obtain ⟨i, hzi, hui⟩ := hex
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : z i <;> simp_all [cubeWeight]

private theorem sparseCube_moment {r k : ℕ} (d : Fin r → ℕ)
    (hd : (Finset.univ.filter fun i => 1 < d i).card ≤ k) :
    (∑ e : Fin r → Bool, ∏ i, cubeBit (e i) ^ d i) =
      ∑ z ∈ sparseCubeGrid r k, sparseCubeWeight k z * ∏ i, sparseCubeNode (z i) ^ d i := by
  classical
  have vanish (u : Fin r → Bool) (hu : u ∉ cubeMasks r k) :
      (∏ i, cubeAxis (d i) (u i)) = 0 := by
    have hex : ∃ i, u i = true ∧ d i ≤ 1 := by
      by_contra hn
      have sub : (Finset.univ.filter fun i => u i = true) ⊆
          (Finset.univ.filter fun i => 1 < d i) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra h
        exact hn ⟨i, (Finset.mem_filter.mp hi).2, by omega⟩
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_le_card sub).trans hd⟩)
    obtain ⟨i, hi, hdi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact cubeAxis_affine _ hdi)
  calc
    _ = ∏ i, ∑ b : Bool, cubeBit b ^ d i := by rw [Fintype.prod_sum]
    _ = ∏ i, ∑ b : Bool, cubeAxis (d i) b := by simp only [cubeAxis_sum]
    _ = ∑ u : Fin r → Bool, ∏ i, cubeAxis (d i) (u i) := by rw [Fintype.prod_sum]
    _ = ∑ u ∈ cubeMasks r k, ∏ i, cubeAxis (d i) (u i) :=
      (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => vanish u hu).symm
    _ = ∑ u ∈ cubeMasks r k, ∑ z : Fin r → Option Bool,
          (∏ i, cubeWeight (u i) (z i)) * ∏ i, sparseCubeNode (z i) ^ d i := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [cubeAxis, Fintype.prod_sum, Finset.prod_mul_distrib]
    _ = ∑ z : Fin r → Option Bool, sparseCubeWeight k z * ∏ i, sparseCubeNode (z i) ^ d i := by
      rw [Finset.sum_comm]
      simp only [sparseCubeWeight, Finset.sum_mul]
    _ = _ := (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
      rw [sparseCubeWeight_outside z hz, zero_mul]).symm

private noncomputable def cubeEval {V : Type} {r : ℕ} (t : Fin r → ℚ) :
    MvPolynomial (V ⊕ Fin r) ℚ →ₐ[ℚ] MvPolynomial V ℚ :=
  aeval (Sum.elim X fun i => C (t i))

private theorem cubeEval_monomial {V : Type} [Fintype V] {r : ℕ}
    (t : Fin r → ℚ) (d : (V ⊕ Fin r) →₀ ℕ) (a : ℚ) :
    cubeEval t (monomial d a) =
      (C a * ∏ v : V, X v ^ d (.inl v)) * C (∏ i, t i ^ d (.inr i)) := by
  classical
  unfold cubeEval
  rw [aeval_monomial, Finsupp.prod_fintype]
  · simp [Fintype.prod_sum_type, map_prod, map_pow, mul_assoc]
  · intro i
    simp

private theorem sparseCube_identity {V : Type} [Fintype V] {r k : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) ℚ)
    (hp : ∀ d ∈ p.support, (Finset.univ.filter fun i : Fin r => 1 < d (.inr i)).card ≤ k) :
    (∑ e : Fin r → Bool, cubeEval (fun i => cubeBit (e i)) p) =
      ∑ z ∈ sparseCubeGrid r k, C (sparseCubeWeight k z) *
        cubeEval (fun i => sparseCubeNode (z i)) p := by
  classical
  let m (d : (V ⊕ Fin r) →₀ ℕ) := monomial d (p.coeff d)
  have expand (t : Fin r → ℚ) :
      cubeEval t p = ∑ d ∈ p.support, cubeEval t (m d) := by
    rw [← map_sum]
    exact congrArg (cubeEval t) p.as_sum
  have oneTerm (d : (V ⊕ Fin r) →₀ ℕ) (hd : d ∈ p.support) :
      (∑ e : Fin r → Bool, cubeEval (fun i => cubeBit (e i)) (m d)) =
        ∑ z ∈ sparseCubeGrid r k, C (sparseCubeWeight k z) *
          cubeEval (fun i => sparseCubeNode (z i)) (m d) := by
    calc
      _ = (C (p.coeff d) * ∏ v : V, X v ^ d (.inl v)) *
          C (∑ e : Fin r → Bool, ∏ i, cubeBit (e i) ^ d (.inr i)) := by
        simp only [m, cubeEval_monomial, map_sum, Finset.mul_sum]
      _ = _ := by
        rw [sparseCube_moment (fun i => d (.inr i)) (hp d hd)]
        simp only [m, cubeEval_monomial, map_sum, map_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
  calc
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, cubeEval (fun i => cubeBit (e i)) (m d) := by
      simp only [expand]
      exact Finset.sum_comm
    _ = ∑ d ∈ p.support, ∑ z ∈ sparseCubeGrid r k, C (sparseCubeWeight k z) *
          cubeEval (fun i => sparseCubeNode (z i)) (m d) :=
      Finset.sum_congr rfl oneTerm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [expand, Finset.mul_sum]

private def cubeGate {V : Type} (l : ℕ → MvPolynomial V ℚ) (k : ℕ)
    (p : MvPolynomial V ℚ) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
    (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j)

private theorem cubeCopy {V : Type} {l L : ℕ → MvPolynomial V ℚ} {k K : ℕ}
    {p : MvPolynomial V ℚ} (j : ℕ → ℕ)
    (hj : ∀ i < k, j i < K ∧ L (j i) = l i)
    (h : cubeGate l k p) : cubeGate L K p := by
  rcases h with hx | hc | ⟨i, hi, a, ha, he⟩ | ⟨i, hi, a, ha, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨j i, (hj i hi).1, j a, (hj a ha).1,
      by simpa only [(hj i hi).2, (hj a ha).2] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j i, (hj i hi).1, j a, (hj a ha).1,
      by simpa only [(hj i hi).2, (hj a ha).2] using he⟩))

private theorem cubeCombine {V : Type} {p q : MvPolynomial V ℚ} {s t : ℕ}
    (op : MvPolynomial V ℚ → MvPolynomial V ℚ → MvPolynomial V ℚ)
    (hop : op = (· + ·) ∨ op = (· * ·)) (hp : Computes p s) (hq : Computes q t) :
    Computes (op p q) (s + t + 1) := by
  obtain ⟨l, hl, a, ha, hap⟩ := hp
  obtain ⟨m, hm, b, hb, hbq⟩ := hq
  let L j := if j < s then l j else if j < s + t then m (j - s) else op p q
  have left (i : ℕ) (hi : i < s) : L i = l i := by simp [L, hi]
  have right (i : ℕ) (hi : i < t) : L (s + i) = m i := by
    have h₁ : ¬s + i < s := by omega
    have h₂ : s + i < s + t := by omega
    simp [L, h₁, h₂, hi]
  have last : L (s + t) = op p q := by simp [L]
  refine ⟨L, ?_, s + t, by omega, last⟩
  intro j hj
  change cubeGate L j (L j)
  by_cases h₁ : j < s
  · rw [left j h₁]
    exact cubeCopy id (fun i hi => ⟨hi, left i (hi.trans h₁)⟩) (hl j h₁)
  by_cases h₂ : j < s + t
  · obtain ⟨i, hi, rfl⟩ : ∃ i < t, j = s + i := ⟨j - s, by omega, by omega⟩
    rw [right i hi]
    exact cubeCopy (s + ·) (fun k hk => ⟨by omega, right k (hk.trans hi)⟩) (hm i hi)
  · have he : j = s + t := by omega
    subst j
    rw [last]
    have h₃ := (left a ha).trans hap
    have h₄ := (right b hb).trans hbq
    rcases hop with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s+b, by omega, by rw [h, h₃, h₄]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s+b, by omega, by rw [h, h₃, h₄]⟩))

private theorem cubeConst {V : Type} (a : ℚ) : Computes (C a : MvPolynomial V ℚ) 1 :=
  ⟨fun _ => C a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by decide, rfl⟩

private theorem cubeEval_computes {V : Type} {r s : ℕ} (t : Fin r → ℚ)
    {p : MvPolynomial (V ⊕ Fin r) ℚ} (h : Computes p s) : Computes (cubeEval t p) s := by
  obtain ⟨l, hl, a, ha, he⟩ := h
  refine ⟨fun i => cubeEval t (l i), ?_, a, ha, congrArg (cubeEval t) he⟩
  intro j hj
  rcases hl j hj with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, k, hk, he⟩ | ⟨i, hi, k, hk, he⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, cubeEval]⟩
    | inr i => exact Or.inr (Or.inl ⟨t i, by simp [hv, cubeEval]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc, cubeEval]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, k, hk, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, k, hk, by simp [he]⟩))

-- The exceptional coordinates may be different in every monomial.
-- For fixed k the grid has only ∑_{j≤k} binom(r,j) 2^j points.
theorem computes_boolean_sum_of_sparse_nonlinearity {V : Type} [Fintype V] {r k s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) ℚ) (hs : Computes p s)
    (hk : ∀ d ∈ p.support, (Finset.univ.filter fun i : Fin r => 1 < d (.inr i)).card ≤ k) :
    Computes (∑ e : Fin r → Bool,
      aeval (Sum.elim X fun i => if e i then 1 else 0) p)
      (1 + (sparseCubeGrid r k).card * (s + 3)) := by
  classical
  have evalBit (e : Fin r → Bool) :
      (aeval (Sum.elim X fun i => if e i then 1 else 0) p : MvPolynomial V ℚ) =
        cubeEval (fun i => cubeBit (e i)) p := by
    unfold cubeEval
    have hv : (Sum.elim (X : V → MvPolynomial V ℚ) fun i => if e i then 1 else 0) =
        Sum.elim X (fun i => C (cubeBit (e i))) := by
      funext v
      cases v with
      | inl v => rfl
      | inr i => cases h : e i <;> simp [cubeBit, h]
    rw [hv]
  simp only [evalBit, sparseCube_identity p hk]
  have build (t : Finset (Fin r → Option Bool)) :
      Computes (∑ z ∈ t, C (sparseCubeWeight k z) * cubeEval (fun i => sparseCubeNode (z i)) p)
        (1 + t.card * (s + 3)) := by
    induction t using Finset.induction_on with
    | empty => simpa using (cubeConst (V := V) 0)
    | @insert z t hz ih =>
      have term := cubeCombine (· * ·) (Or.inr rfl) (cubeConst (sparseCubeWeight k z))
        (cubeEval_computes (fun i => sparseCubeNode (z i)) hs)
      have total := cubeCombine (· + ·) (Or.inl rfl) term ih
      rw [Finset.sum_insert hz, Finset.card_insert_of_notMem hz]
      convert total using 1 <;> ring
  exact build _
```
