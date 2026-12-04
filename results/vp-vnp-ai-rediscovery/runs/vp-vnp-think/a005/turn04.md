```lean
set_option maxHeartbeats 1000000 in
theorem booleanSum_is_coeff_of_packed_input {F V : Type} [CommSemiring F] [Fintype V]
    {r d : ℕ} (g : MvPolynomial (V ⊕ Fin r) F) (hd : g.totalDegree ≤ d) :
    let b := 2*d + 2
    let T : MvPolynomial (Option V) F := X none
    let Y : ℕ → MvPolynomial (Option V) F := fun i => T ^ (b^i)
    let H : MvPolynomial (Option V) F → MvPolynomial (Option V) F :=
      fun z => (∑ j ∈ Finset.range d, z^j) + (z^d + z^d)
    let read : MvPolynomial (Option V) F →+* Polynomial (MvPolynomial V F) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial V F))
        (fun v => match v with
          | none => Polynomial.X
          | some x => Polynomial.C (X x))
    (∑ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
        (fun i => if e i then 1 else 0)) g) =
      (read (aeval (Sum.elim (fun x : V => X (some x)) (fun i : Fin r => Y i.val)) g *
        ∏ i ∈ Finset.range r, H (Y i))).coeff (∑ i : Fin r, b ^ i.val * d) := by
  intro b T Y H D
  classical
  let L : Polynomial (MvPolynomial V F) := Polynomial.X
  let w : Fin r → ℕ := fun i => b ^ i.val
  let W (a : Fin r → ℕ) := ∑ i : Fin r, w i * a i
  let N := W (fun _ => d)
  let q (j : Fin (d+1)) : MvPolynomial V F := if j.val = d then 2 else 1
  let Q (z : Fin r → Fin (d+1)) := ∏ i : Fin r, q (z i)
  let u : V ⊕ Fin r → MvPolynomial (Option V) F :=
    Sum.elim (fun x => X (some x)) (fun i => Y i.val)
  let E : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial (Option V) F := aeval u
  let J := ∏ j ∈ Finset.range r, H (Y j)
  let ev (e : Fin r → Bool) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
    aeval (Sum.elim X (fun i => if e i then 1 else 0))
  change (∑ e : Fin r → Bool, ev e g) = (D (E g * J)).coeff N
  rw [map_mul]

  have hDX (x : V) : D (X (some x)) = Polynomial.C (X x) := by simp [D]
  have hDC (c : F) : D (C c) = Polynomial.C (C c) := by simp [D]
  have hY (i : ℕ) : D (Y i) = L ^ (b^i) := by simp [D, Y, T, L]

  have sumFin {S : Type} [AddCommMonoid S] (f : ℕ → S) (n : ℕ) :
      (∑ i : Fin n, f i.val) = ∑ j ∈ Finset.range n, f j := by
    first
    | exact Fin.sum_univ_eq_sum_range f n
    | induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
        exact congrArg (fun z => z + f n) ih
  have prodFin {S : Type} [CommMonoid S] (f : ℕ → S) (n : ℕ) :
      (∏ i : Fin n, f i.val) = ∏ j ∈ Finset.range n, f j := by
    first
    | exact Fin.prod_univ_eq_prod_range f n
    | induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.prod_univ_castSucc, Finset.prod_range_succ]
        exact congrArg (fun z => z * f n) ih
  have distribute {S I : Type} [CommSemiring S] [Fintype I] (f : Fin r → I → S) :
      (∏ i : Fin r, ∑ j : I, f i j) = ∑ z : Fin r → I, ∏ i : Fin r, f i (z i) :=
    Fintype.prod_sum _
  have prodPow (k : Fin r → ℕ) :
      (∏ i : Fin r, L ^ k i) = L ^ (∑ i : Fin r, k i) := by
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, pow_add]
  have sumCoeff {I : Type} (s : Finset I) (f : I → Polynomial (MvPolynomial V F)) :
      (∑ i ∈ s, f i).coeff N = ∑ i ∈ s, (f i).coeff N := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp only [Finset.sum_insert hi, Polynomial.coeff_add, ih]

  have hH (i : Fin r) : D (H (Y i.val)) =
      ∑ j : Fin (d+1), Polynomial.C (q j) * L ^ (w i * j.val) := by
    let t (j : ℕ) : Polynomial (MvPolynomial V F) :=
      Polynomial.C (if j = d then (2 : MvPolynomial V F) else 1) * L ^ (w i * j)
    change D (H (Y i.val)) = ∑ j : Fin (d+1), t j.val
    rw [sumFin, Finset.sum_range_succ]
    have hs : (∑ j ∈ Finset.range d, t j) = ∑ j ∈ Finset.range d, L ^ (w i * j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ d := (Finset.mem_range.mp hj).ne
      simp [t, hne]
    rw [hs]
    have htwo : Polynomial.C (2 : MvPolynomial V F) = (2 : Polynomial (MvPolynomial V F)) := by
      simp only [← one_add_one_eq_two, map_add, map_one]
    simp only [H, map_add, map_sum, map_pow, hY, ← pow_mul, t, if_pos rfl, htwo, two_mul, w]
  have hJ : D J = ∑ z : Fin r → Fin (d+1),
      Polynomial.C (Q z) * L ^ W (fun i => (z i).val) := by
    calc
      _ = ∏ j ∈ Finset.range r, D (H (Y j)) := by simp only [J, map_prod]
      _ = ∏ i : Fin r, D (H (Y i.val)) := (prodFin (fun j => D (H (Y j))) r).symm
      _ = ∏ i : Fin r, ∑ j : Fin (d+1), Polynomial.C (q j) * L ^ (w i * j.val) :=
        Finset.prod_congr rfl fun i _ => hH i
      _ = _ := by
        rw [distribute]
        apply Finset.sum_congr rfl
        intro z _
        simp only [Q, W, Finset.prod_mul_distrib, map_prod, prodPow]

  have uniqueDigits : ∀ {n : ℕ} (a v : Fin n → ℕ),
      (∀ i, a i < b) → (∀ i, v i < b) →
      (∑ i : Fin n, b ^ i.val * a i) = (∑ i : Fin n, b ^ i.val * v i) →
      a = v := by
    intro n
    induction n with
    | zero =>
      intro a v _ _ _
      funext i
      exact Fin.elim0 i
    | succ n ih =>
      intro a v ha hv h
      let tail (t : Fin (n+1) → ℕ) := ∑ i : Fin n, b ^ i.val * t i.succ
      have split (t : Fin (n+1) → ℕ) :
          (∑ i : Fin (n+1), b ^ i.val * t i) = t 0 + b * tail t := by
        rw [Fin.sum_univ_succ]
        simp [tail, pow_succ', Finset.mul_sum, Nat.mul_assoc]
      rw [split a, split v] at h
      have h0 : a 0 = v 0 := by
        simpa [Nat.add_mod, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hv 0)]
          using congrArg (fun k : ℕ => k % b) h
      rw [h0] at h
      have ht : tail a = tail v :=
        Nat.eq_of_mul_eq_mul_left (by dsimp [b]; omega) (Nat.add_left_cancel h)
      have hs := ih (fun i => a i.succ) (fun i => v i.succ)
        (fun i => ha i.succ) (fun i => hv i.succ) ht
      funext i
      exact Fin.cases h0 (fun j => congrFun hs j) i

  have evalMon {U : Type} (v : V ⊕ Fin r → MvPolynomial U F)
      (m : (V ⊕ Fin r) →₀ ℕ) (c : F) :
      aeval v (monomial m c) =
        (C c * ∏ x : V, v (.inl x) ^ m (.inl x)) *
          ∏ i : Fin r, v (.inr i) ^ m (.inr i) := by
    calc
      _ = C c * ∏ x : V ⊕ Fin r, v x ^ m x := by
        rw [aeval_monomial]
        apply congrArg ((C c : MvPolynomial U F) * ·)
        change (∏ x ∈ m.support, v x ^ m x) = _
        apply Finset.prod_subset (Finset.subset_univ _)
        intro x _ hx
        have hx0 : m x = 0 := by simpa [Finsupp.mem_support_iff] using hx
        simp [hx0]
      _ = _ := by rw [Fintype.prod_sum_type, ← mul_assoc]

  have monCase (m : (V ⊕ Fin r) →₀ ℕ) (c : F) (hm : ∀ i : Fin r, m (.inr i) ≤ d) :
      (∑ e : Fin r → Bool, ev e (monomial m c)) =
        (D (E (monomial m c)) * D J).coeff N := by
    let a : Fin r → ℕ := fun i => m (.inr i)
    let c0 : MvPolynomial V F := C c * ∏ x : V, X x ^ m (.inl x)
    let zstar : Fin r → Fin (d+1) := fun i => ⟨d - a i, by omega⟩
    have ha (i : Fin r) : a i ≤ d := hm i
    have moment (j : ℕ) : (∑ t : Bool, (if t then (1 : MvPolynomial V F) else 0) ^ j) =
        if j = 0 then 2 else 1 := by cases j <;> simp
    have hleft : (∑ e : Fin r → Bool, ev e (monomial m c)) = c0 * Q zstar := by
      calc
        _ = ∑ e : Fin r → Bool,
            c0 * ∏ i : Fin r, (if e i then (1 : MvPolynomial V F) else 0) ^ a i := by
          apply Finset.sum_congr rfl
          intro e _
          exact evalMon (Sum.elim (X : V → MvPolynomial V F) (fun i => if e i then 1 else 0)) m c
        _ = c0 * ∏ i : Fin r, ∑ t : Bool, (if t then (1 : MvPolynomial V F) else 0) ^ a i := by
          rw [← Finset.mul_sum, distribute]
        _ = _ := by
          apply congrArg (c0 * ·)
          apply Finset.prod_congr rfl
          intro i _
          rw [moment]
          have hi := ha i
          have hiff : d - a i = d ↔ a i = 0 := by omega
          simp only [q, zstar, hiff]
    have hE : D (E (monomial m c)) = Polynomial.C c0 * L ^ W a := by
      change D (aeval u (monomial m c)) = _
      rw [evalMon]
      change D ((C c * ∏ x : V, X (some x) ^ m (.inl x)) *
        ∏ i : Fin r, Y i.val ^ a i) = _
      simp only [c0, W, w, map_mul, map_prod, map_pow, hY, hDX, hDC, ← pow_mul, prodPow]
    have hit (z : Fin r → Fin (d+1)) :
        W a + W (fun i => (z i).val) = N ↔ z = zstar := by
      have hadd : W a + W (fun i => (z i).val) = W (fun i => a i + (z i).val) := by
        simp [W, Nat.mul_add, Finset.sum_add_distrib]
      rw [hadd]
      constructor
      · intro h
        have he : (fun i => a i + (z i).val) = (fun _ : Fin r => d) :=
          uniqueDigits _ _
            (by intro i; have := ha i; have := (z i).isLt; dsimp [b]; omega)
            (by intro i; dsimp [b]; omega) h
        funext i
        apply Fin.ext
        have hi := congrFun he i
        change a i + (z i).val = d at hi
        change (z i).val = d - a i
        omega
      · rintro rfl
        have he : (fun i => a i + (zstar i).val) = (fun _ : Fin r => d) := by
          funext i
          change a i + (d - a i) = d
          have := ha i
          omega
        exact congrArg W he
    have term (z : Fin r → Fin (d+1)) :
        ((Polynomial.C c0 * L ^ W a) *
          (Polynomial.C (Q z) * L ^ W (fun i => (z i).val))).coeff N =
        if z = zstar then c0 * Q z else 0 := by
      have hp : (Polynomial.C c0 * L ^ W a) *
          (Polynomial.C (Q z) * L ^ W (fun i => (z i).val)) =
          Polynomial.C (c0 * Q z) * L ^ (W a + W (fun i => (z i).val)) := by
        rw [map_mul, pow_add]
        ac_rfl
      rw [hp, Polynomial.coeff_C_mul]
      simp only [L, Polynomial.coeff_X_pow]
      by_cases hz : z = zstar
      · subst z
        simp [(hit zstar).2 rfl]
      · have hi := mt (hit z).1 hz
        simp [hz, hi, Ne.symm hi]
    rw [hleft, hE, hJ, Finset.mul_sum, sumCoeff]
    simp only [term] <;> simp

  calc
    _ = ∑ m ∈ g.support, ∑ e : Fin r → Bool, ev e (monomial m (g.coeff m)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (ev e) g.as_sum
    _ = ∑ m ∈ g.support, (D (E (monomial m (g.coeff m))) * D J).coeff N := by
      apply Finset.sum_congr rfl
      intro m hm
      apply monCase
      intro i
      by_cases hi : m (.inr i) = 0
      · simp [hi]
      · have hle : m (.inr i) ≤ m.sum (fun _ k => k) :=
          Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hi)
        exact hle.trans ((le_totalDegree hm).trans hd)
    _ = (∑ m ∈ g.support, D (E (monomial m (g.coeff m))) * D J).coeff N :=
      (sumCoeff _ _).symm
    _ = _ := by rw [← Finset.sum_mul, ← map_sum, ← map_sum, ← g.as_sum]
```
