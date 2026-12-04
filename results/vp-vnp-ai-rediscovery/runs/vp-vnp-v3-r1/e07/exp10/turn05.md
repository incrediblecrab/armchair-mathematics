```lean
theorem pencil_counts (m b : ℕ) (c : Fin m → ℕ)
    (hw : b + (∑ i, c i * 2 ^ (i : ℕ)) + 1 = 2 ^ m)
    (hc : b + ∑ i, c i ≤ m) :
    b + ∑ i, c i = m ∧ (b = 0 → ∀ i, c i = 1) := by
  induction m generalizing b with
  | zero => exact ⟨Nat.le_zero.mp hc, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    let t (i : Fin m) := c i.succ
    rw [Fin.sum_univ_succ] at hw hc ⊢
    have hw' : b + c 0 + (∑ i, t i * 2 ^ (i : ℕ)) * 2 + 1 = 2 ^ m * 2 := by
      simpa only [t, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        ← Nat.mul_assoc, ← Finset.sum_mul, Nat.add_assoc] using hw
    change b + (c 0 + ∑ i, t i) ≤ m + 1 at hc
    let k := (b + c 0) / 2
    have hpar : b + c 0 = 2 * k + 1 := by dsimp [k]; omega
    have htw : k + (∑ i, t i * 2 ^ (i : ℕ)) + 1 = 2 ^ m := by omega
    have htc : k + ∑ i, t i ≤ m := by omega
    obtain ⟨heq, hall⟩ := ih k t htw htc
    have hk : k = 0 := by omega
    change b + (c 0 + ∑ i, t i) = m + 1 ∧ _
    refine ⟨by omega, fun hb i => ?_⟩
    exact Fin.cases (by omega : c 0 = 1) (fun j => hall hk j) i

theorem pencil_weight_iff (m : ℕ) (f : Fin m → Fin m) :
    (∑ i, 2 ^ (f i : ℕ)) = 2 ^ m - 1 ↔ Function.Bijective f := by
  classical
  let c (j : Fin m) : ℕ := ∑ i, if f i = j then 1 else 0
  have count_weight (w : Fin m → ℕ) :
      (∑ j, c j * w j) = ∑ i, w (f i) := by
    simp only [c, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  constructor
  · intro h
    have hpos : 0 < 2 ^ m := pow_pos (by decide) _
    have hw := count_weight (fun j => 2 ^ (j : ℕ))
    have hc : ∑ j, c j = m := by simpa using count_weight (fun _ => 1)
    have hall := (pencil_counts m 0 c (by simpa only [Nat.zero_add] using
      (show (∑ i, c i * 2 ^ (i : ℕ)) + 1 = 2 ^ m by omega))
      (by omega)).2 rfl
    have hs : Function.Surjective f := by
      intro j
      by_contra! hmiss
      have hz : c j = 0 := by simp [c, hmiss]
      have := hall j
      omega
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · intro h
    calc
      _ = ∑ j : Fin m, (2 : ℕ) ^ (j : ℕ) :=
        (Equiv.ofBijective f h).sum_comp (fun j => (2 : ℕ) ^ (j : ℕ))
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j)]
        simpa using Nat.geomSum_eq (m := 2) (by decide) m

theorem pencil_prod_monomial {R I : Type*} [CommSemiring R] (s : Finset I)
    (w : I → ℕ) (a : I → R) :
    (∏ i ∈ s, Polynomial.monomial (w i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, w i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact (map_one (Polynomial.C : R →+* Polynomial R)).symm
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      Polynomial.monomial_mul_monomial]

theorem pencil_sign_trivial {R : Type*} [Ring R] [CharP R 2]
    (u : ℤˣ) (x : R) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def, CharTwo.neg_eq]

theorem pencil_det_coeff {R : Type*} [CommRing R] [CharP R 2] (m : ℕ)
    (a : Fin m → Fin m → Fin m → R) :
    (Matrix.det (Matrix.of fun i j : Fin m =>
      ∑ k : Fin m, Polynomial.monomial (2 ^ (k : ℕ)) (a i j k))).coeff (2 ^ m - 1) =
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
        ∏ i : Fin m, a (σ i) i (τ i) := by
  classical
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply, pencil_sign_trivial, Fintype.prod_sum, pencil_prod_monomial,
    Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  let W (f : Fin m → Fin m) : R := ∏ i, a (σ i) i (f i)
  calc
    _ = ∑ f : Fin m → Fin m, if Function.Bijective f then W f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : Function.Bijective f
      · rw [if_pos h, (pencil_weight_iff m f).mpr h, Polynomial.coeff_monomial_same]
      · have hn := (pencil_weight_iff m f).not.mpr h
        rw [if_neg h]
        simp [Polynomial.coeff_monomial, Ne.symm hn, hn]
    _ = _ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij'
        (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
        (fun (τ : Equiv.Perm (Fin m)) _ => ⇑τ)
        (fun _ _ => Finset.mem_univ _)
        (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.bijective⟩)
        (fun _ _ => rfl) (fun _ _ => Equiv.ext fun _ => rfl) (fun _ _ => rfl)

def pencilEdges {m : ℕ} (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
    Finset (Fin m × Fin m × Fin m) :=
  Finset.univ.image fun i => (p.1 i, i, p.2 i)

theorem pencilEdges_inj (m : ℕ) : Function.Injective (@pencilEdges m) := by
  intro p q hpq
  have he (i : Fin m) : p.1 i = q.1 i ∧ p.2 i = q.2 i := by
    have hm : (p.1 i, i, p.2 i) ∈ pencilEdges p :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [hpq] at hm
    unfold pencilEdges at hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have hji : j = i := congrArg (fun z : Fin m × Fin m × Fin m => z.2.1) hj
    subst j
    exact ⟨(congrArg Prod.fst hj).symm,
      (congrArg (fun z : Fin m × Fin m × Fin m => z.2.2) hj).symm⟩
  exact Prod.ext (Equiv.ext fun i => (he i).1) (Equiv.ext fun i => (he i).2)

theorem pencilEdges_card (m : ℕ) :
    (Finset.univ.image (@pencilEdges m)).card = m.factorial * m.factorial := by
  rw [Finset.card_image_of_injective _ (pencilEdges_inj m), Finset.card_univ]
  simp [Fintype.card_perm]

example : (Finset.univ.image (@pencilEdges 3)).card = 36 := by
  rw [pencilEdges_card]
  decide
```
