```lean
noncomputable def pairedLift {F V : Type} [Field F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) :
    MvPolynomial (V ⊕ (Fin r ⊕ Fin r)) F :=
  ∑ e : Fin r → Bool,
    (aeval (Sum.elim (fun v => X (Sum.inl v)) (fun i => if e i then 1 else 0)) p :
      MvPolynomial (V ⊕ (Fin r ⊕ Fin r)) F) *
    ∏ i : Fin r,
      (if e i then X (Sum.inr (Sum.inl i)) else 1 - X (Sum.inr (Sum.inl i))) *
      (if e i then X (Sum.inr (Sum.inr i)) else 1 - X (Sum.inr (Sum.inr i)))

private abbrev plLegal {F V : Type} [Field F] (l : ℕ → MvPolynomial V F) (k : ℕ) :=
  (∃ v : V, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem plCopy {F V : Type} [Field F] {l L : ℕ → MvPolynomial V F} {k : ℕ}
    (h : plLegal l k) (H : ∀ i ≤ k, L i = l i) : plLegal L k := by
  unfold plLegal at h ⊢
  rw [H k le_rfl]
  rcases h with h | h | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
      simpa only [H i hi.le, H j hj.le] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
      simpa only [H i hi.le, H j hj.le] using he⟩))

private theorem plPad {F V : Type} [Field F] {p : MvPolynomial V F} {s t : ℕ}
    (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  let L (i : ℕ) := if i < s then l i else C (0 : F)
  have old {i : ℕ} (hi : i < s) : L i = l i := if_pos hi
  refine ⟨L, ?_, o, by omega, (old ho).trans hout⟩
  intro k hk
  by_cases h : k < s
  · exact plCopy (l := l) (L := L) (k := k) (hl k h)
      (fun i hi => old (hi.trans_lt h))
  · exact Or.inr (Or.inl ⟨0, if_neg h⟩)

private theorem plStep {F W : Type} [Field F] {p : MvPolynomial W F} {s : ℕ}
    (hp : Computes p s) (y z w : W) :
    Computes (p * ((X z + (X y + C (-1 : F))) * (X w + (X y + C (-1 : F))))) (s + 9) := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  let u : MvPolynomial W F := X y + C (-1 : F)
  let A : MvPolynomial W F := X z + u
  let B : MvPolynomial W F := X w + u
  let T : ℕ → MvPolynomial W F
    | 0 => X y
    | 1 => C (-1)
    | 2 => u
    | 3 => X z
    | 4 => A
    | 5 => X w
    | 6 => B
    | 7 => A * B
    | _ => p * (A * B)
  let L (i : ℕ) := if i < s then l i else T (i - s)
  have old {i : ℕ} (hi : i < s) : L i = l i := if_pos hi
  have tailEq (j : ℕ) : L (s + j) = T j := by
    simp only [L, if_neg (show ¬ s + j < s by omega), show s + j - s = j by omega]
  refine ⟨L, ?_, s + 8, by omega, tailEq 8⟩
  intro k hk
  by_cases h : k < s
  · exact plCopy (l := l) (L := L) (k := k) (hl k h)
      (fun i hi => old (hi.trans_lt h))
  · obtain ⟨j, hj, hkj⟩ : ∃ j : ℕ, j < 9 ∧ k = s + j :=
      ⟨k - s, by omega, by omega⟩
    subst k
    rw [tailEq]
    interval_cases j
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr (Or.inl ⟨-1, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s + 0, by omega, s + 1, by omega,
        congrArg₂ (· + ·) (tailEq 0).symm (tailEq 1).symm⟩))
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨s + 3, by omega, s + 2, by omega,
        congrArg₂ (· + ·) (tailEq 3).symm (tailEq 2).symm⟩))
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨s + 5, by omega, s + 2, by omega,
        congrArg₂ (· + ·) (tailEq 5).symm (tailEq 2).symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨s + 4, by omega, s + 6, by omega,
        congrArg₂ (· * ·) (tailEq 4).symm (tailEq 6).symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨o, by omega, s + 7, by omega,
        congrArg₂ (· * ·) ((old ho).trans hout).symm (tailEq 7).symm⟩))

private abbrev PlAll (V : Type) (r : ℕ) := (V ⊕ (Fin r ⊕ Fin r)) ⊕ Fin r

private def plEmb {V : Type} {r : ℕ} : V ⊕ Fin r → PlAll V r :=
  Sum.elim (fun v => Sum.inl (Sum.inl v)) Sum.inr

-- For a false bit both factors acquire a minus sign, so no sign remains.
private noncomputable def plMask {F V : Type} [Field F] {r : ℕ} (i : Fin r) :
    MvPolynomial (PlAll V r) F :=
  let u : MvPolynomial (PlAll V r) F := X (Sum.inr i) + C (-1 : F)
  (X (Sum.inl (Sum.inr (Sum.inl i))) + u) * (X (Sum.inl (Sum.inr (Sum.inr i))) + u)

private noncomputable def plVerifier {F V : Type} [Field F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : MvPolynomial (PlAll V r) F :=
  rename plEmb p * ∏ i : Fin r, plMask i

private theorem plMask_degree {F V : Type} [Field F] {r : ℕ} (i : Fin r) :
    (plMask (F := F) (V := V) i).totalDegree ≤ 2 := by
  have lin (z : PlAll V r) :
      (X z + (X (Sum.inr i) + C (-1 : F)) : MvPolynomial (PlAll V r) F).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;> simp
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (lin (Sum.inl (Sum.inr (Sum.inl i)))) (lin (Sum.inl (Sum.inr (Sum.inr i)))))

private theorem plBounds {F V : Type} [Field F] {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s) :
    (plVerifier p).totalDegree ≤ p.totalDegree + 2 * r ∧
      Computes (plVerifier p) (s + 9 * r) := by
  classical
  let q := rename (plEmb (V := V) (r := r)) p
  let mask (i : Fin r) : MvPolynomial (PlAll V r) F := plMask i
  have H (S : Finset (Fin r)) :
      (q * ∏ i ∈ S, mask i).totalDegree ≤ p.totalDegree + 2 * S.card ∧
        Computes (q * ∏ i ∈ S, mask i) (s + 9 * S.card) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, mul_one, Finset.card_empty, Nat.mul_zero, Nat.add_zero]
      exact ⟨MvPolynomial.totalDegree_rename_le _ _, computes_rename _ hp⟩
    | @insert i S hi ih =>
      have hcard : (insert i S).card = S.card + 1 := by simp [hi]
      have hprod : q * (∏ j ∈ insert i S, mask j) = (q * ∏ j ∈ S, mask j) * mask i := by
        rw [Finset.prod_insert hi]
        ac_rfl
      rw [hcard, hprod]
      constructor
      · calc
          _ ≤ (q * ∏ j ∈ S, mask j).totalDegree + (mask i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ (p.totalDegree + 2 * S.card) + 2 :=
            Nat.add_le_add ih.1 (plMask_degree (V := V) (F := F) i)
          _ = _ := by omega
      · rw [show s + 9 * (S.card + 1) = (s + 9 * S.card) + 9 by omega]
        exact plStep ih.2 (Sum.inr i) (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inl (Sum.inr (Sum.inr i)))
  simpa only [plVerifier, q, mask, Finset.card_univ, Fintype.card_fin] using H Finset.univ

private theorem plSpec {F V : Type} [Field F] {r : ℕ} (p : MvPolynomial (V ⊕ Fin r) F) :
    pairedLift p = ∑ e : Fin r → Bool,
      aeval (Sum.elim X fun i => if e i then 1 else 0) (plVerifier p) := by
  classical
  unfold pairedLift
  apply Finset.sum_congr rfl
  intro e _
  let ev : MvPolynomial (PlAll V r) F →ₐ[F] MvPolynomial (V ⊕ (Fin r ⊕ Fin r)) F :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  change _ = ev (rename plEmb p * ∏ i : Fin r, plMask i)
  rw [map_mul, map_prod]
  apply congrArg₂ (· * ·)
  · induction p using MvPolynomial.induction_on with
    | C c => simp [ev]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp =>
      simp only [map_mul]
      exact congrArg₂ (· * ·) hp (by cases v <;> simp [ev, plEmb])
  · apply Finset.prod_congr rfl
    intro i _
    cases h : e i <;> simp [ev, plMask, h] <;> ring

theorem pairedLift_mem_VNP {F : Type} [Field F] (V : ℕ → Type) [∀ n, Fintype (V n)]
    (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (V n ⊕ Fin (r n)) F)
    (hg : ({ vars := fun n => V n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F) :
    ({ vars := fun n => V n ⊕ (Fin (r n) ⊕ Fin (r n)),
       poly := fun n => pairedLift (g n) } : Family F) ∈ VNP F := by
  classical
  obtain ⟨a, ha⟩ := hg
  refine ⟨r, fun n => plVerifier (g n), ?_, fun n => plSpec (g n)⟩
  let b := a + 4 + 10 * (a + 1)
  refine ⟨b, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  change Fintype.card (V n ⊕ Fin (r n)) ≤ n ^ a + a at hv
  change (g n).totalDegree ≤ n ^ a + a at hd
  change Computes (g n) (n ^ a + a) at hc
  simp only [Fintype.card_sum, Fintype.card_fin] at hv
  obtain ⟨hd', hc'⟩ := plBounds (g n) hc
  have budget : 10 * (n ^ a + a) ≤ n ^ b + b := by
    by_cases hn : n ≤ 1
    · have hpow : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hn a
      dsimp only [b]
      omega
    · have h4 : 10 ≤ n ^ 4 :=
        (show 10 ≤ 2 ^ 4 by decide).trans (Nat.pow_le_pow_left (by omega : 2 ≤ n) 4)
      have hb : n ^ (a + 4) ≤ n ^ b :=
        Nat.pow_le_pow_right (by omega : 0 < n) (show a + 4 ≤ b by dsimp [b]; omega)
      rw [pow_add] at hb
      have hx := (Nat.mul_le_mul_left (n ^ a) h4).trans hb
      dsimp only [b] at hx ⊢
      omega
  change Fintype.card ((V n ⊕ (Fin (r n) ⊕ Fin (r n))) ⊕ Fin (r n)) ≤ n ^ b + b ∧
    (plVerifier (g n)).totalDegree ≤ n ^ b + b ∧ Computes (plVerifier (g n)) (n ^ b + b)
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact ⟨by omega, by omega, plPad hc' (by omega)⟩
```
