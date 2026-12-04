```lean
theorem booleanSum_eq_single_packed_coeff {A : Type} [CommSemiring A]
    {r d : ℕ} (p : MvPolynomial (Fin r) A) (hd : p.totalDegree ≤ d) :
    let b := 2 * d + 2
    let w : Fin r → ℕ := fun i => b ^ i.val
    let K : Polynomial A := ∏ i : Fin r, ∑ j : Fin (d + 1),
      Polynomial.C (if j.val = d then (2 : A) else 1) *
        Polynomial.X ^ (w i * j.val)
    (∑ e : Fin r → Bool, aeval (fun i => if e i then (1 : A) else 0) p) =
      (aeval (fun i => (Polynomial.X : Polynomial A) ^ w i) p * K).coeff
        (∑ i : Fin r, w i * d) := by
  intro b w K
  classical
  let T : Polynomial A := Polynomial.X
  let W (u : Fin r → ℕ) := ∑ i : Fin r, w i * u i
  let N := W (fun _ => d)
  let q (j : Fin (d + 1)) : A := if j.val = d then 2 else 1
  let Q (z : Fin r → Fin (d + 1)) := ∏ i : Fin r, q (z i)
  let E : MvPolynomial (Fin r) A →ₐ[A] Polynomial A :=
    aeval (fun i => T ^ w i)
  let ev (e : Fin r → Bool) : MvPolynomial (Fin r) A →ₐ[A] A :=
    aeval (fun i => if e i then 1 else 0)
  change (∑ e : Fin r → Bool, ev e p) = (E p * K).coeff N

  have sumCoeff {I : Type} (s : Finset I) (f : I → Polynomial A) :
      (∑ i ∈ s, f i).coeff N = ∑ i ∈ s, (f i).coeff N := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp only [Finset.sum_insert hi, Polynomial.coeff_add, ih]

  have uniqueDigits : ∀ {n : ℕ} (u v : Fin n → ℕ),
      (∀ i, u i < b) → (∀ i, v i < b) →
      (∑ i : Fin n, b ^ i.val * u i) = (∑ i : Fin n, b ^ i.val * v i) →
      u = v := by
    intro n
    induction n with
    | zero =>
      intro u v _ _ _
      funext i
      exact Fin.elim0 i
    | succ n ih =>
      intro u v hu hv h
      let tail (t : Fin (n + 1) → ℕ) := ∑ i : Fin n, b ^ i.val * t i.succ
      have split (t : Fin (n + 1) → ℕ) :
          (∑ i : Fin (n + 1), b ^ i.val * t i) = t 0 + b * tail t := by
        rw [Fin.sum_univ_succ]
        simp [tail, pow_succ', Finset.mul_sum, Nat.mul_assoc]
      rw [split u, split v] at h
      have h0 : u 0 = v 0 := by
        simpa [Nat.add_mod, Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)]
          using congrArg (fun k : ℕ => k % b) h
      rw [h0] at h
      have ht : tail u = tail v :=
        Nat.eq_of_mul_eq_mul_left (by dsimp [b]; omega) (Nat.add_left_cancel h)
      have hs := ih (fun i => u i.succ) (fun i => v i.succ)
        (fun i => hu i.succ) (fun i => hv i.succ) ht
      funext i
      exact Fin.cases h0 (fun j => congrFun hs j) i

  have distribute {S J : Type} [CommSemiring S] [Fintype J] (f : Fin r → J → S) :
      (∏ i : Fin r, ∑ j : J, f i j) =
        ∑ z : Fin r → J, ∏ i : Fin r, f i (z i) := by
    first
    | exact Fintype.prod_sum _
    | simpa using (Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset J)) f)
    | exact?
  have prodPow {S : Type} [CommMonoid S] (x : S) (k : Fin r → ℕ) :
      (∏ i : Fin r, x ^ k i) = x ^ (∑ i : Fin r, k i) := by
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, pow_add]
  have hK : K = ∑ z : Fin r → Fin (d + 1),
      Polynomial.C (Q z) * T ^ W (fun i => (z i).val) := by
    change (∏ i : Fin r, ∑ j : Fin (d + 1),
      Polynomial.C (q j) * T ^ (w i * j.val)) = _
    rw [distribute]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Q, W, Finset.prod_mul_distrib, map_prod, prodPow]

  have evalMon {S : Type} [CommSemiring S] [Algebra A S]
      (u : Fin r → S) (m : Fin r →₀ ℕ) (c : A) :
      aeval u (monomial m c) = algebraMap A S c * ∏ i : Fin r, u i ^ m i := by
    rw [aeval_monomial]
    apply congrArg (algebraMap A S c * ·)
    change (∏ i ∈ m.support, u i ^ m i) = _
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have hi0 : m i = 0 := by simpa [Finsupp.mem_support_iff] using hi
    simp [hi0]

  have monCase (m : Fin r →₀ ℕ) (c : A) (hm : ∀ i, m i ≤ d) :
      (∑ e : Fin r → Bool, ev e (monomial m c)) =
        (E (monomial m c) * K).coeff N := by
    let zstar : Fin r → Fin (d + 1) := fun i => ⟨d - m i, by omega⟩
    have moment (a : ℕ) : (∑ t : Bool, (if t then (1 : A) else 0) ^ a) =
        if a = 0 then 2 else 1 := by
      cases a <;> simp <;> norm_num
    have hleft : (∑ e : Fin r → Bool, ev e (monomial m c)) = c * Q zstar := by
      calc
        _ = ∑ e : Fin r → Bool, c * ∏ i : Fin r, (if e i then (1 : A) else 0) ^ m i := by
          apply Finset.sum_congr rfl
          intro e _
          simpa [ev] using evalMon (fun i => if e i then (1 : A) else 0) m c
        _ = c * ∏ i : Fin r, ∑ t : Bool, (if t then (1 : A) else 0) ^ m i := by
          rw [← Finset.mul_sum, distribute]
        _ = _ := by
          apply congrArg (c * ·)
          apply Finset.prod_congr rfl
          intro i _
          rw [moment]
          have hi := hm i
          have hiff : d - m i = d ↔ m i = 0 := by omega
          simp only [q, zstar, hiff]
    have hE : E (monomial m c) = Polynomial.C c * T ^ W (fun i => m i) := by
      change aeval (fun i => T ^ w i) (monomial m c) = _
      rw [evalMon]
      change Polynomial.C c * (∏ i : Fin r, (T ^ w i) ^ m i) = _
      simp only [← pow_mul, prodPow, W]

    have hit (z : Fin r → Fin (d + 1)) :
        W (fun i => m i) + W (fun i => (z i).val) = N ↔ z = zstar := by
      have hadd : W (fun i => m i) + W (fun i => (z i).val) =
          W (fun i => m i + (z i).val) := by
        simp [W, Nat.mul_add, Finset.sum_add_distrib]
      rw [hadd]
      constructor
      · intro h
        have he : (fun i => m i + (z i).val) = (fun _ : Fin r => d) :=
          uniqueDigits _ _
            (by intro i; have := hm i; have := (z i).isLt; dsimp [b]; omega)
            (by intro i; dsimp [b]; omega) h
        funext i
        apply Fin.ext
        have hi := congrFun he i
        change m i + (z i).val = d at hi
        change (z i).val = d - m i
        omega
      · rintro rfl
        have he : (fun i => m i + (zstar i).val) = (fun _ : Fin r => d) := by
          funext i
          change m i + (d - m i) = d
          have := hm i
          omega
        exact congrArg W he
    have term (z : Fin r → Fin (d + 1)) :
        ((Polynomial.C c * T ^ W (fun i => m i)) *
          (Polynomial.C (Q z) * T ^ W (fun i => (z i).val))).coeff N =
        if z = zstar then c * Q z else 0 := by
      have hp : (Polynomial.C c * T ^ W (fun i => m i)) *
          (Polynomial.C (Q z) * T ^ W (fun i => (z i).val)) =
          Polynomial.C (c * Q z) * T ^ (W (fun i => m i) + W (fun i => (z i).val)) := by
        rw [map_mul, pow_add]
        ac_rfl
      rw [hp, Polynomial.coeff_C_mul]
      simp only [T, Polynomial.coeff_X_pow]
      by_cases hz : z = zstar
      · subst z
        have hi := (hit zstar).2 rfl
        simp [hi]
      · have hi := mt (hit z).1 hz
        simp [hz, hi, Ne.symm hi]
    rw [hleft, hE, hK, Finset.mul_sum, sumCoeff]
    simp only [term] <;> simp

  calc
    _ = ∑ m ∈ p.support, ∑ e : Fin r → Bool, ev e (monomial m (p.coeff m)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (ev e) p.as_sum
    _ = ∑ m ∈ p.support, (E (monomial m (p.coeff m)) * K).coeff N := by
      apply Finset.sum_congr rfl
      intro m hm
      apply monCase
      intro i
      by_cases hi : m i = 0
      · simp [hi]
      · have hle : m i ≤ m.sum (fun _ k => k) :=
          Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hi)
        exact hle.trans ((le_totalDegree hm).trans hd)
    _ = (∑ m ∈ p.support, E (monomial m (p.coeff m)) * K).coeff N :=
      (sumCoeff _ _).symm
    _ = _ := by
      rw [← Finset.sum_mul, ← map_sum, ← p.as_sum]
```
