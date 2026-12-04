```lean
namespace WitnessSlack

private def xWeight {V W : Type} : V ⊕ W → ℕ → ℕ
  | .inl _, n => n
  | .inr _, _ => 0

private def yWeight {V W : Type} : V ⊕ W → ℕ → ℕ
  | .inl _, _ => 0
  | .inr _, n => n

private theorem split_weight {V W : Type} (d : (V ⊕ W) →₀ ℕ) :
    (∑ v ∈ d.support, xWeight v (d v)) +
      (∑ v ∈ d.support, yWeight v (d v)) = d.sum (fun _ n => n) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases v <;> simp [xWeight, yWeight]

private theorem bits_le_yWeight {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) :
    r ≤ ∑ v ∈ d.support, yWeight v (d v) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ = ∑ _v ∈ t, 1 := by simp
    _ ≤ ∑ v ∈ t, yWeight v (d v) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact Nat.one_le_iff_ne_zero.mpr (hd i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

private theorem degree_prod {V I : Type} (t : Finset I)
    (f : I → MvPolynomial V (ZMod 2)) (w : I → ℕ)
    (h : ∀ i ∈ t, (f i).totalDegree ≤ w i) :
    (∏ i ∈ t, f i).totalDegree ≤ ∑ i ∈ t, w i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

private theorem degree_sum {V I : Type} (t : Finset I)
    (f : I → MvPolynomial V (ZMod 2)) (k : ℕ)
    (h : ∀ i ∈ t, (f i).totalDegree ≤ k) :
    (∑ i ∈ t, f i).totalDegree ≤ k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

private theorem degree_X_power {V : Type} (i : V) (n : ℕ) :
    ((X i : MvPolynomial V (ZMod 2)) ^ n).totalDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add ih (by simp))

private theorem degree_plug_true {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (c : ZMod 2) :
    (plugBits (fun _ => true) (monomial d c)).totalDegree ≤
      ∑ v ∈ d.support, xWeight v (d v) := by
  classical
  let h : V ⊕ Fin r → MvPolynomial V (ZMod 2) := Sum.elim X (fun _ => 1)
  unfold plugBits
  rw [aeval_monomial]
  change ((C c : MvPolynomial V (ZMod 2)) *
    (∏ v ∈ d.support, (h v) ^ (d v))).totalDegree ≤ _
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, Nat.zero_add]
  apply degree_prod
  intro v _
  cases v with
  | inl i => exact degree_X_power i _
  | inr i => simp [h, xWeight]

/-- Boolean summation in characteristic two spends one unit of total degree
on each witness bit, even when the verifier is not multilinear. -/
theorem sum_plugBits_degree_le_slack {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p).totalDegree ≤ p.totalDegree - r := by
  classical
  let B (q : MvPolynomial (V ⊕ Fin r) (ZMod 2)) : MvPolynomial V (ZMod 2) :=
    ∑ e : Fin r → Bool, plugBits e q
  have Bsum {I : Type} (t : Finset I) (q : I → MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
      B (∑ i ∈ t, q i) = ∑ i ∈ t, B (q i) := by
    simp only [B, map_sum]
    exact Finset.sum_comm
  change (B p).totalDegree ≤ p.totalDegree - r
  conv_lhs => rw [p.as_sum]
  rw [Bsum]
  apply degree_sum
  intro d hd
  dsimp only [B]
  rw [sum_plugBits_monomial]
  split_ifs with hall
  · have hx := degree_plug_true d (p.coeff d)
    have hy := bits_le_yWeight d hall
    have hxy := split_weight d
    have ht := le_totalDegree hd
    omega
  · simp

end WitnessSlack
```
