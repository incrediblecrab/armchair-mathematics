```lean
noncomputable def wfBitSum {R V : Type} [CommSemiring R] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) : MvPolynomial V R :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

structure WFVerifier (F : Type) [Field F] (m : ℕ) where
  v : ℕ
  r : ℕ
  p : MvPolynomial (Fin v ⊕ Fin r) F
  vars_le : v + r ≤ m
  deg_le : p.totalDegree ≤ m
  comp : Computes p m

def WFGood (F : Type) [Field F] (m s : ℕ) : Prop :=
  ∀ c : WFVerifier F m, Computes (wfBitSum c.p) s

private theorem wf_deg_prod {R V I : Type} [CommSemiring R]
    (s : Finset I) (q : I → MvPolynomial V R) :
    (∏ i ∈ s, q i).totalDegree ≤ ∑ i ∈ s, (q i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem wf_degree_subst {F V U : Type} [Field F]
    (f : V → MvPolynomial U F) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial V F) : (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  have hmon (d : V →₀ ℕ) (c : F) :
      (aeval f (monomial d c)).totalDegree ≤ d.sum (fun _ n => n) := by
    rw [aeval_monomial]
    calc
      _ ≤ ((algebraMap F (MvPolynomial U F)) c).totalDegree +
          (d.prod fun i n => f i ^ n).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = (∏ i ∈ d.support, f i ^ d i).totalDegree := by
        change (C c : MvPolynomial U F).totalDegree + _ = _
        simp [Finsupp.prod]
      _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := wf_deg_prod _ _
      _ ≤ ∑ i ∈ d.support, d i := by
        apply Finset.sum_le_sum
        intro i _
        exact (MvPolynomial.totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (d i) (hf i))
      _ = _ := rfl
  have he : aeval f p = ∑ d ∈ p.support, aeval f (monomial d (p.coeff d)) := by
    rw [← map_sum]
    exact congrArg (fun z => aeval f z) p.as_sum
  rw [he]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro d hd
  exact (hmon d _).trans (MvPolynomial.le_totalDegree hd)

theorem wf_degree_bits {F V : Type} [Field F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : (wfBitSum p).totalDegree ≤ p.totalDegree := by
  classical
  unfold wfBitSum
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro e _
  apply wf_degree_subst
  rintro (v | i)
  · simp
  · cases h : e i <;> simp [h]

theorem wfBitSum_rename {F V U : Type} [Field F] {r : ℕ}
    (h : V → U) (p : MvPolynomial (V ⊕ Fin r) F) :
    wfBitSum (rename (Sum.map h (id : Fin r → Fin r)) p) = rename h (wfBitSum p) := by
  classical
  unfold wfBitSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl v => simp [hp]
    | inr j => cases he : e j <;> simp [he, hp]

theorem wf_budget_dom (b k : ℕ) : ∃ a : ℕ, ∀ n : ℕ,
    n ^ b + b ≤ n ^ a + a ∧ (n ^ b + b) ^ k + k ≤ n ^ a + a := by
  let a := (b + 1) * k + (b + 1) + k + (b + 1) ^ k
  have hba : b + 1 ≤ a := by dsimp [a]; omega
  have hka : k ≤ a := by dsimp [a]; omega
  have hbig : (b + 1) ^ k + k ≤ a := by dsimp [a]; omega
  have hprod : (b + 1) * k ≤ a := by dsimp [a]; omega
  refine ⟨a, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hn' := Nat.pow_le_pow_left hn b
    rw [one_pow] at hn'
    have hsmall : n ^ b + b ≤ b + 1 := by omega
    have hsmall' := Nat.pow_le_pow_left hsmall k
    omega
  · have hpos : 0 < n := by omega
    have h2 : 2 ≤ n := by omega
    have hbn : b ≤ n ^ b :=
      (Nat.le_of_lt (Nat.lt_two_pow_self (n := b))).trans (Nat.pow_le_pow_left h2 b)
    have hBn : n ^ b + b ≤ n ^ (b + 1) := calc
      _ ≤ n ^ b * 2 := by omega
      _ ≤ n ^ b * n := Nat.mul_le_mul_left _ h2
      _ = _ := (pow_succ n b).symm
    constructor
    · exact Nat.add_le_add (Nat.pow_le_pow_right hpos (by omega : b ≤ a)) (by omega)
    · apply Nat.add_le_add _ hka
      calc
        _ ≤ (n ^ (b + 1)) ^ k := Nat.pow_le_pow_left hBn k
        _ = n ^ ((b + 1) * k) := (pow_mul _ _ _).symm
        _ ≤ n ^ a := Nat.pow_le_pow_right hpos hprod

theorem wf_collapse_of_good (F : Type) [Field F] (k : ℕ)
    (hg : ∀ m s : ℕ, m ^ k + k ≤ s → WFGood F m s) : VNP F ⊆ VP F := by
  classical
  rintro f ⟨r, g, ⟨b, hb⟩, he⟩
  obtain ⟨a, ha⟩ := wf_budget_dom b k
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := hb n
  change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ n ^ b + b at hv
  rw [Fintype.card_sum, Fintype.card_fin] at hv
  let m := n ^ b + b
  let iso := Fintype.equivFin (f.vars n)
  let c : WFVerifier F m :=
    { v := Fintype.card (f.vars n)
      r := r n
      p := rename (Sum.map (⇑iso) (id : Fin (r n) → Fin (r n)))) (g n)
      vars_le := hv
      deg_le := (MvPolynomial.totalDegree_rename_le _ _).trans hd
      comp := computes_rename _ hc }
  have ho : f.poly n = wfBitSum (g n) := he n
  rw [ho]
  refine ⟨(Nat.le_add_right _ _).trans (hv.trans (ha n).1),
    (wf_degree_bits _).trans (hd.trans (ha n).1), ?_⟩
  have hs := computes_rename (⇑iso.symm) (hg m _ (ha n).2 c)
  change Computes (rename (⇑iso.symm)
    (wfBitSum (rename (Sum.map (⇑iso) (id : Fin (r n) → Fin (r n)))) (g n)))) _ at hs
  simpa [wfBitSum_rename, MvPolynomial.rename_rename, Function.comp_def] using hs
```
