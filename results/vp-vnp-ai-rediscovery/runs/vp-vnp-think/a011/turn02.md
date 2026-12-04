```lean
noncomputable def sparseCubeRule {A : Type*} [CommRing A] (t : A) :
    (r k : ℕ) → ((Fin r → A) → A) → A
  | 0, _, f => f Fin.elim0
  | r + 1, 0, f =>
      sparseCubeRule t r 0 (fun z => f (Fin.cons t z))
  | r + 1, k + 1, f =>
      sparseCubeRule t r (k + 1) (fun z => f (Fin.cons t z)) +
        ((1 - t) * sparseCubeRule t r k (fun z => f (Fin.cons 0 z)) +
          t * sparseCubeRule t r k (fun z => f (Fin.cons 1 z)) -
          sparseCubeRule t r k (fun z => f (Fin.cons t z)))

private theorem sparseRule_scale {A : Type*} [CommRing A] (t : A)
    (r k : ℕ) (a : A) (f : (Fin r → A) → A) :
    sparseCubeRule t r k (fun z => a * f z) = a * sparseCubeRule t r k f := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    cases k <;> simp only [sparseCubeRule, ih] <;> ring

private theorem sparseRule_sum {A D : Type*} [CommRing A] (t : A)
    (r k : ℕ) (s : Finset D) (f : D → (Fin r → A) → A) :
    sparseCubeRule t r k (fun z => ∑ d ∈ s, f d z) =
      ∑ d ∈ s, sparseCubeRule t r k (f d) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    cases k <;>
      simp only [sparseCubeRule, ih, Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]

private theorem sparseRule_moment {A : Type*} [CommRing A] (t : A)
    (r k : ℕ) (d : Fin r → ℕ)
    (h : (∑ i, if 1 < d i then 1 else 0) ≤ k) :
    sparseCubeRule t r k (fun z => ∏ i, z i ^ d i) =
      ∏ i, if d i = 0 then 1 else t := by
  induction r generalizing k with
  | zero => simp [sparseCubeRule]
  | succ r ih =>
    let f : (Fin r → A) → A := fun z => ∏ i, z i ^ d i.succ
    have head_eq (u : A) :
        (fun z : Fin r → A => ∏ i, (Fin.cons u z : Fin (r+1) → A) i ^ d i) =
          (fun z => u ^ d 0 * f z) := by
      funext z
      simp [Fin.prod_univ_succ, f]
    rw [Fin.sum_univ_succ] at h
    rw [Fin.prod_univ_succ (fun i : Fin (r+1) => if d i = 0 then (1 : A) else t)]
    have tail_eq (j : ℕ) (hj : (∑ i : Fin r, if 1 < d i.succ then 1 else 0) ≤ j) :
        sparseCubeRule t r j f = ∏ i : Fin r, if d i.succ = 0 then 1 else t :=
      ih (k := j) (d := fun i => d i.succ) hj
    have big := tail_eq k (by omega)
    cases k with
    | zero =>
      have hn : ¬ 1 < d 0 := by
        intro hn
        simp only [if_pos hn] at h
        omega
      simp only [sparseCubeRule, head_eq, sparseRule_scale, big]
      rcases (show d 0 = 0 ∨ d 0 = 1 by omega) with hz | ho <;> simp [*]
    | succ k =>
      by_cases hn : 1 < d 0
      · have small := tail_eq k (by simp only [if_pos hn] at h; omega)
        have hne : d 0 ≠ 0 := by omega
        simp only [sparseCubeRule, head_eq, sparseRule_scale, big, small]
        simp [hne]
      · simp only [sparseCubeRule, head_eq, sparseRule_scale, big]
        rcases (show d 0 = 0 ∨ d 0 = 1 by omega) with hz | ho
        · simp [hz] <;> ring
        · simp [ho]

private theorem sparseRule_expand {R A : Type*} [CommRing R] [CommRing A]
    {r : ℕ} (φ : R →+* A) (z : Fin r → A) (p : MvPolynomial (Fin r) R) :
    MvPolynomial.eval₂Hom φ z p =
      ∑ d ∈ p.support, φ (p.coeff d) * ∏ i, z i ^ d i := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  change MvPolynomial.eval₂ φ z (MvPolynomial.monomial d (p.coeff d)) = _
  rw [MvPolynomial.eval₂_monomial]
  apply congrArg (φ (p.coeff d) * ·)
  change (∏ i ∈ d.support, z i ^ d i) = _
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have hdi : d i = 0 := by simpa using hi
  simp [hdi]

theorem sparseCubeRule_eq_diagonal {R A : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) (t : A) (r k : ℕ) (p : MvPolynomial (Fin r) R)
    (h : ∀ d ∈ p.support, (∑ i, if 1 < d i then 1 else 0) ≤ k) :
    sparseCubeRule t r k (fun z => MvPolynomial.eval₂Hom φ z p) =
      ∑ d ∈ p.support, φ (p.coeff d) * ∏ i, if d i = 0 then 1 else t := by
  classical
  let m (d : Fin r →₀ ℕ) (z : Fin r → A) := φ (p.coeff d) * ∏ i, z i ^ d i
  have he : (fun z => MvPolynomial.eval₂Hom φ z p) =
      (fun z : Fin r → A => ∑ d ∈ p.support, m d z) :=
    funext fun z => sparseRule_expand φ z p
  rw [he, sparseRule_sum t r k p.support m]
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only [m]
  rw [sparseRule_scale, sparseRule_moment t r k d (h d hd)]

private theorem sparseRule_topMoment {R : Type*} [CommRing R] [CharP R 2]
    {r : ℕ} (d : Fin r → ℕ) (c : R) :
    (Polynomial.C c * ∏ i, if d i = 0 then 1 else (Polynomial.X : Polynomial R)).coeff r =
      ∑ e : Fin r → Bool, c * ∏ i, (if e i then (1 : R) else 0) ^ d i := by
  classical
  have hsep :
      (∏ i, ∑ b : Bool, (if b then (1 : R) else 0) ^ d i) =
        ∑ e : Fin r → Bool, ∏ i, (if e i then (1 : R) else 0) ^ d i := by
    first
    | exact Fintype.prod_sum _
    | exact Fintype.prod_sum (fun i b => (if b then (1 : R) else 0) ^ d i)
    | simpa using Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset Bool))
        (fun i b => (if b then (1 : R) else 0) ^ d i)
    | exact?
  have htwo : (2 : R) = 0 := by
    simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : R)
  have hb (m : ℕ) :
      (∑ b : Bool, (if b then (1 : R) else 0) ^ m) = if m = 0 then 0 else 1 := by
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    by_cases hm : m = 0 <;> simp [hu, hm, htwo]
  rw [← Finset.mul_sum, ← hsep, Polynomial.coeff_C_mul]
  simp only [hb]
  apply congrArg (c * ·)
  by_cases hall : ∀ i, d i ≠ 0
  · simp [hall]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp hall
    have hz : d i = 0 := by simpa using hi
    have hr : (∏ j, if d j = 0 then (0 : R) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
    rw [hr]
    let u := Finset.univ.filter fun j : Fin r => d j ≠ 0
    have hu : u < Finset.univ := lt_of_le_of_ne (Finset.subset_univ _) (by
      intro he
      have hiu : i ∈ u := by rw [he]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hiu).2 hz)
    have hlt : u.card < r := by simpa using Finset.card_lt_card hu
    have hp : (∏ j, if d j = 0 then 1 else (Polynomial.X : Polynomial R)) =
        Polynomial.X ^ u.card := by
      calc
        _ = ∏ _j ∈ u, (Polynomial.X : Polynomial R) := by
          unfold u
          rw [Finset.prod_filter]
          apply Finset.prod_congr rfl
          intro j _
          by_cases hj : d j = 0 <;> simp [hj]
        _ = _ := by simp
    rw [hp]
    simp [Polynomial.coeff_X_pow, Nat.ne_of_gt hlt]

private theorem sparseRule_coeff_sum {R D : Type*} [CommRing R]
    (s : Finset D) (q : D → Polynomial R) (n : ℕ) :
    (∑ d ∈ s, q d).coeff n = ∑ d ∈ s, (q d).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem sparse_nonlinearity_boolean_sum_char_two {R : Type*} [CommRing R] [CharP R 2]
    (r k : ℕ) (p : MvPolynomial (Fin r) R)
    (h : ∀ d ∈ p.support, (∑ i, if 1 < d i then 1 else 0) ≤ k) :
    (sparseCubeRule (Polynomial.X : Polynomial R) r k
      (fun z => MvPolynomial.eval₂Hom Polynomial.C z p)).coeff r =
      ∑ e : Fin r → Bool,
        MvPolynomial.eval₂Hom (RingHom.id R) (fun i => if e i then 1 else 0) p := by
  classical
  rw [sparseCubeRule_eq_diagonal Polynomial.C (Polynomial.X : Polynomial R) r k p h,
    sparseRule_coeff_sum]
  calc
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool,
          p.coeff d * ∏ i, (if e i then (1 : R) else 0) ^ d i := by
      apply Finset.sum_congr rfl
      intro d _
      exact sparseRule_topMoment d (p.coeff d)
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support,
          p.coeff d * ∏ i, (if e i then (1 : R) else 0) ^ d i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact (sparseRule_expand (RingHom.id R) (fun i => if e i then (1 : R) else 0) p).symm
```
