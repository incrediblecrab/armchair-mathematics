```lean
namespace PhamMotion

open MvPolynomial
open scoped Polynomial
open UniqueFactorizationMonoid

private theorem degree_cap {a b c u v w M : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : b*c + c*a + a*b ≤ a*b*c)
    (hu : a*u ≤ M) (hv : b*v ≤ M) (hw : c*w ≤ M) : u+v+w ≤ M := by
  have H : (u+v+w)*(a*b*c) ≤ M*(a*b*c) := calc
    (u+v+w)*(a*b*c) = (a*u)*(b*c) + (b*v)*(c*a) + (c*w)*(a*b) := by ring
    _ ≤ M*(b*c) + M*(c*a) + M*(a*b) := by gcongr
    _ = M*(b*c + c*a + a*b) := by ring
    _ ≤ M*(a*b*c) := Nat.mul_le_mul_left M hs
  by_contra! h
  exact (not_lt_of_ge H) (Nat.mul_lt_mul_of_pos_right h (by positivity))

private theorem abc_nonzero {K : Type*} [Field K] [CharZero K]
    (x y z : K[X]) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : b*c + c*a + a*b ≤ a*b*c) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (he : x^a + y^b + z^c = 0) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 := by
  classical
  rcases Polynomial.abc (pow_ne_zero _ hx) (pow_ne_zero _ hy) (pow_ne_zero _ hz)
      hxy.pow he with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · have hdvd : x^a * y^b * z^c ∣ (x*y*z)^(a+b+c) := by
      simp only [mul_pow]
      exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow x (by omega))
        (pow_dvd_pow y (by omega))) (pow_dvd_pow z (by omega))
    have hr : radical (x^a*y^b*z^c) ∣ (x*y*z)^(a+b+c) := radical_dvd_self.trans hdvd
    have hsf : Squarefree (radical (x^a*y^b*z^c)) := squarefree_radical
    have hd := Polynomial.natDegree_le_of_dvd (hsf.isRadical _ _ hr)
      (mul_ne_zero (mul_ne_zero hx hy) hz)
    rw [Polynomial.natDegree_mul (mul_ne_zero hx hy) hz, Polynomial.natDegree_mul hx hy] at hd
    simp only [Polynomial.natDegree_pow] at h₁ h₂ h₃
    let M := max (max (a*x.natDegree) (b*y.natDegree)) (c*z.natDegree)
    have hcap := degree_cap ha hb hc hs (M := M)
      (u := x.natDegree) (v := y.natDegree) (w := z.natDegree)
      (by dsimp [M]; omega) (by dsimp [M]; omega) (by dsimp [M]; omega)
    dsimp [M] at hcap
    omega
  · have d0 (p : K[X]) (h : p.derivative = 0) : p.natDegree = 0 :=
      (congrArg Polynomial.natDegree (Polynomial.eq_C_of_derivative_eq_zero h)).trans
        (Polynomial.natDegree_C _)
    simpa [Polynomial.natDegree_pow, ha.ne', hb.ne', hc.ne'] using
      And.intro (d0 _ h₁) (And.intro (d0 _ h₂) (d0 _ h₃))

private theorem pair_coprime {R : Type*} [CommRing R]
    (x y z u v w : R) (a b c : ℕ)
    (hu : u*x + v*y + w*z = 1) (he : x^(a+1) + y^(b+1) + z^c = 0) :
    IsCoprime x y := by
  have aux (n : ℕ) : ∃ s t : R, s*x + t*y + (w*z)^n = 1 := by
    induction n with
    | zero => exact ⟨0,0,by simp⟩
    | succ n ih =>
      obtain ⟨s,t,h⟩ := ih
      refine ⟨s + (w*z)^n*u, t + (w*z)^n*v, ?_⟩
      rw [pow_succ]
      linear_combination h + (w*z)^n * hu
  obtain ⟨s,t,h⟩ := aux c
  rw [mul_pow] at h
  rw [pow_succ x a, pow_succ y b] at he
  refine ⟨s - w^c*x^a, t - w^c*y^b, ?_⟩
  linear_combination h - w^c * he

theorem primitive_triple_constant {K : Type*} [Field K] [CharZero K]
    (x y z u v w : K[X]) (a b c : ℕ)
    (hs : (b+1)*(c+1) + (c+1)*(a+1) + (a+1)*(b+1) ≤ (a+1)*(b+1)*(c+1))
    (hu : u*x + v*y + w*z = 1) (he : x^(a+1) + y^(b+1) + z^(c+1) = 0) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 := by
  have xy := pair_coprime x y z u v w a b (c+1) hu he
  have yz := pair_coprime y z x v w u b c (a+1) (by linear_combination hu)
    (by linear_combination he)
  have zx := pair_coprime z x y w u v c a (b+1) (by linear_combination hu)
    (by linear_combination he)
  have other {p q : K[X]} (h : IsCoprime p q) (hp : p = 0) : q.natDegree = 0 := by
    obtain ⟨l,r,hr⟩ := h
    rw [hp,mul_zero,zero_add] at hr
    have hq : IsUnit q := isUnit_of_mul_isUnit_right (hr.symm ▸ isUnit_one)
    obtain ⟨t,_,ht⟩ := Polynomial.isUnit_iff.mp hq
    rw [← ht, Polynomial.natDegree_C]
  by_cases hx : x = 0
  · exact ⟨by simp [hx], other xy hx, other zx.symm hx⟩
  by_cases hy : y = 0
  · exact ⟨other xy.symm hy, by simp [hy], other yz hy⟩
  by_cases hz : z = 0
  · exact ⟨other zx hz, other yz.symm hz, by simp [hz]⟩
  exact abc_nonzero x y z _ _ _ (by omega) (by omega) (by omega) hs hx hy hz xy he

private theorem diff_ideal_unit {K : Type*} [Field K] [CharZero K] (J : Ideal K[X])
    (hD : ∀ p ∈ J, Polynomial.derivative p ∈ J)
    (hex : ∃ p ∈ J, p ≠ 0) : (1 : K[X]) ∈ J := by
  obtain ⟨p,hp,hp0⟩ := hex
  suffices H : ∀ n : ℕ, ∀ q : K[X], q.natDegree = n → q ∈ J → q ≠ 0 → 1 ∈ J from
    H _ p rfl hp hp0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hqn hq hq0
    by_cases hn : n = 0
    · have he := Polynomial.eq_C_of_natDegree_eq_zero (hqn.trans hn)
      have hc : q.coeff 0 ≠ 0 := fun h => hq0 (he.trans (by rw [h,map_zero]))
      have hm : Polynomial.C (q.coeff 0) ∈ J := he ▸ hq
      have hh := J.mul_mem_left (Polynomial.C (q.coeff 0)⁻¹) hm
      rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at hh
    · have hqdeg : q.natDegree ≠ 0 := fun h => hn (hqn.symm.trans h)
      have hd : q.derivative ≠ 0 := fun h => hqdeg
        ((congrArg Polynomial.natDegree (Polynomial.eq_C_of_derivative_eq_zero h)).trans
          (Polynomial.natDegree_C _))
      exact ih _ ((Polynomial.natDegree_derivative_lt hqdeg).trans_eq hqn)
        q.derivative rfl (hD q hq) hd

private theorem derivative_span {K : Type*} [Field K] (S : Set K[X])
    (hS : ∀ p ∈ S, Polynomial.derivative p ∈ Ideal.span S) :
    ∀ p ∈ Ideal.span S, Polynomial.derivative p ∈ Ideal.span S := by
  let J := Ideal.span S
  let L : Ideal K[X] :=
    { carrier := {p | p ∈ J ∧ Polynomial.derivative p ∈ J}
      zero_mem' := ⟨J.zero_mem, by simp⟩
      add_mem' := by
        intro p q hp hq
        exact ⟨J.add_mem hp.1 hq.1, by
          rw [Polynomial.derivative_add]
          exact J.add_mem hp.2 hq.2⟩
      smul_mem' := by
        intro a p hp
        refine ⟨J.mul_mem_left a hp.1, ?_⟩
        change Polynomial.derivative (a * p) ∈ J
        rw [Polynomial.derivative_mul]
        apply J.add_mem <;> first | exact J.mul_mem_left _ hp.1 | exact J.mul_mem_left _ hp.2 }
  have h : Ideal.span S ≤ L :=
    Ideal.span_le.mpr (fun x hx => ⟨Ideal.subset_span hx,hS x hx⟩)
  exact fun p hp => (h hp).2

private theorem bezout3 {K : Type*} [Field K] (x y z : K[X])
    (hone : (1 : K[X]) ∈ Ideal.span ({x,y,z} : Set _)) :
    ∃ u v w : K[X], u*x + v*y + w*z = 1 := by
  let B : Ideal K[X] :=
    { carrier := {p | ∃ u v w : K[X], u*x + v*y + w*z = p}
      zero_mem' := ⟨0,0,0,by simp⟩
      add_mem' := by
        rintro p q ⟨u,v,w,rfl⟩ ⟨l,m,n,rfl⟩
        exact ⟨u+l,v+m,w+n,by ring⟩
      smul_mem' := by
        rintro a p ⟨u,v,w,rfl⟩
        refine ⟨a*u,a*v,a*w,?_⟩
        change _ = a * _
        ring }
  have h : Ideal.span ({x,y,z} : Set _) ≤ B := by
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨1,0,0,by simp⟩
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨0,1,0,by simp⟩
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨0,0,1,by simp⟩
  exact h hone

theorem differential_orbit_stationary
    {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Field K] [CharZero K]
    (π : MvPolynomial (Fin 3) k →ₐ[k] A) (hπ : Function.Surjective π)
    (a b c : ℕ)
    (hs : (b+1)*(c+1) + (c+1)*(a+1) + (a+1)*(b+1) ≤ (a+1)*(b+1)*(c+1))
    (he : π (X 0)^(a+1) + π (X 1)^(b+1) + π (X 2)^(c+1) = 0)
    (D : Derivation k A A)
    (hvertex : ∀ (i : Fin 3) p, π p = D (π (X i)) → MvPolynomial.eval 0 p = 0)
    (f : A →+* K) (E : A →+* K[X]) (h0 : ∀ v, (E v).coeff 0 = f v)
    (hE : ∀ v, (E v).derivative = E (D v)) :
    ∀ v, f (D v) = 0 := by
  classical
  let g (i : Fin 3) := E (π (X i))
  let S : Set K[X] := {g 0, g 1, g 2}
  let J := Ideal.span S
  have hg (i : Fin 3) : g i ∈ S := by fin_cases i <;> simp [S]
  let ρ := ((Ideal.Quotient.mk J).comp E).comp π.toRingHom
  have hX (i : Fin 3) : ρ (X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (hg i))
  have red (p : MvPolynomial (Fin 3) k) : ρ p = ρ (C (MvPolynomial.eval 0 p)) := by
    induction p using MvPolynomial.induction_on with
    | C t => rw [eval_C]
    | add p q hp hq =>
      calc
        _ = ρ p + ρ q := map_add _ _ _
        _ = ρ (C (eval 0 p)) + ρ (C (eval 0 q)) := congrArg₂ (· + ·) hp hq
        _ = _ := by simp only [map_add]
    | mul_X p i hp => simp only [map_mul, hX, eval_X, Pi.zero_apply, map_zero, mul_zero]
  have tangent (i : Fin 3) : (g i).derivative ∈ J := by
    obtain ⟨u,hu⟩ := hπ (D (π (X i)))
    change (E (π (X i))).derivative ∈ J
    rw [hE, ← hu]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ u = 0
    rw [red u, hvertex i u hu, map_zero, map_zero]
  have constG (i : Fin 3) : (g i).natDegree = 0 := by
    by_cases hall : ∀ j, g j = 0
    · simp [hall i]
    obtain ⟨j,hj⟩ := not_forall.mp hall
    have ht : ∀ p ∈ S, Polynomial.derivative p ∈ J := by
      intro p hp
      change p ∈ ({g 0,g 1,g 2} : Set _) at hp
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact tangent 0
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact tangent 1
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact tangent 2
    have hone := diff_ideal_unit J (derivative_span S ht)
      ⟨g j, Ideal.subset_span (hg j), hj⟩
    obtain ⟨u,v,w,hu⟩ := bezout3 _ _ _ hone
    have eqn : g 0^(a+1) + g 1^(b+1) + g 2^(c+1) = 0 := by
      simpa only [g,map_add,map_pow,map_zero] using congrArg E he
    obtain ⟨h₀,h₁,h₂⟩ := primitive_triple_constant _ _ _ _ _ _ a b c hs hu eqn
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have gen (i : Fin 3) : f (D (π (X i))) = 0 := by
    rw [← h0, ← hE]
    change (g i).derivative.coeff 0 = 0
    rw [Polynomial.eq_C_of_natDegree_eq_zero (constG i), Polynomial.derivative_C,
      Polynomial.coeff_zero]
  have allp (p : MvPolynomial (Fin 3) k) : f (D (π p)) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C t =>
      rw [show π (C t) = algebraMap k _ t from π.commutes t]
      simp
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,add_zero]
    | mul_X p i hp =>
      rw [map_mul,D.leibniz]
      change f (π p * D (π (X i)) + π (X i) * D (π p)) = 0
      rw [map_add,map_mul,map_mul,gen i,hp,mul_zero,mul_zero,add_zero]
  intro v
  obtain ⟨p,rfl⟩ := hπ v
  exact allp p

end PhamMotion
```
