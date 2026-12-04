```lean
namespace PhamRigidity

open MvPolynomial
open scoped Polynomial
open UniqueFactorizationMonoid

universe u

namespace Orbit

variable {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Field K] [CharZero K]
variable (D : Derivation k A A) (nil : ∀ x : A, ∃ n : ℕ, D^[n] x = 0)
variable (f : A →+* K)

private theorem iter_zero (n : ℕ) : D^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem killed_late {x : A} {m n : ℕ} (hm : D^[m] x = 0) (hle : m ≤ n) :
    D^[n] x = 0 := by
  rw [show n = (n-m)+m by omega, Function.iterate_add_apply, hm, iter_zero]

noncomputable def orbit (x : A) : K[X] := by
  classical
  exact ∑ j ∈ Finset.range (Nat.find (nil x)),
    Polynomial.monomial j (f (D^[j] x) / (j.factorial : K))

theorem orbit_coeff (x : A) (n : ℕ) :
    (orbit D nil f x).coeff n = f (D^[n] x) / (n.factorial : K) := by
  classical
  change Polynomial.lcoeff K n (∑ j ∈ Finset.range (Nat.find (nil x)),
    Polynomial.monomial j (f (D^[j] x) / (j.factorial : K))) = _
  rw [map_sum]
  change (∑ j ∈ Finset.range (Nat.find (nil x)),
    (Polynomial.monomial j (f (D^[j] x) / (j.factorial : K))).coeff n) = _
  rw [Finset.sum_eq_single n]
  · simp [Polynomial.coeff_monomial]
  · intro j _ hj
    simp [Polynomial.coeff_monomial, Ne.symm hj]
  · intro hn
    have hl : Nat.find (nil x) ≤ n := by simpa using hn
    rw [killed_late D (Nat.find_spec (nil x)) hl, map_zero, zero_div]
    simp

theorem orbit_initial (x : A) : (orbit D nil f x).coeff 0 = f x := by
  rw [orbit_coeff]
  simp

theorem orbit_derivative (x : A) :
    (orbit D nil f x).derivative = orbit D nil f (D x) := by
  ext n
  rw [Polynomial.coeff_derivative, orbit_coeff, orbit_coeff, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h₁ : (n : K) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h₂ : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

private theorem eq_of_initial_derivative (p q : K[X])
    (h₀ : p.coeff 0 = q.coeff 0) (hd : p.derivative = q.derivative) : p = q := by
  have h : (p-q).derivative = 0 := by rw [Polynomial.derivative_sub, hd, sub_self]
  have he := Polynomial.eq_C_of_derivative_eq_zero h
  rw [Polynomial.coeff_sub, h₀, sub_self, map_zero] at he
  exact sub_eq_zero.mp he

theorem orbit_zero : orbit D nil f 0 = 0 := by
  ext n
  rw [orbit_coeff, iter_zero, map_zero, zero_div, Polynomial.coeff_zero]

theorem orbit_add (x y : A) :
    orbit D nil f (x+y) = orbit D nil f x + orbit D nil f y := by
  have hi (n : ℕ) : D^[n] (x+y) = D^[n] x + D^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  ext n
  rw [Polynomial.coeff_add, orbit_coeff, orbit_coeff, orbit_coeff, hi, map_add, add_div]

theorem orbit_mul (x y : A) :
    orbit D nil f (x*y) = orbit D nil f x * orbit D nil f y := by
  obtain ⟨m, hm⟩ := nil x
  obtain ⟨n, hn⟩ := nil y
  suffices H : ∀ l m n : ℕ, ∀ x y : A, m+n=l → D^[m] x = 0 → D^[n] y = 0 →
      orbit D nil f (x*y) = orbit D nil f x * orbit D nil f y from
    H _ m n x y rfl hm hn
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro m n x y he hx hy
    cases m with
    | zero =>
      have hz : x = 0 := hx
      simp only [hz, zero_mul, orbit_zero]
    | succ m =>
      cases n with
      | zero =>
        have hz : y = 0 := hy
        simp only [hz, mul_zero, orbit_zero]
      | succ n =>
        have hx' : D^[m] (D x) = 0 := (Function.iterate_succ_apply D m x) ▸ hx
        have hy' : D^[n] (D y) = 0 := (Function.iterate_succ_apply D n y) ▸ hy
        have h₁ := ih (m + (n+1)) (by omega) m (n+1) (D x) y rfl hx' hy
        have h₂ := ih ((m+1) + n) (by omega) (m+1) n x (D y) rfl hx hy'
        apply eq_of_initial_derivative
        · have mul0 (p q : K[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
            simp [Polynomial.coeff_mul]
          rw [mul0, orbit_initial, orbit_initial, orbit_initial, map_mul]
        · rw [orbit_derivative, D.leibniz]
          change orbit D nil f (x * D y + y * D x) = _
          rw [orbit_add, mul_comm y (D x), h₁, h₂, Polynomial.derivative_mul,
            orbit_derivative, orbit_derivative] <;> ring

noncomputable def curve : A →+* K[X] where
  toFun := orbit D nil f
  map_zero' := orbit_zero D nil f
  map_add' := orbit_add D nil f
  map_mul' := orbit_mul D nil f
  map_one' := by
    apply eq_of_initial_derivative
    · simp [orbit_initial]
    · rw [orbit_derivative, D.map_one_eq_zero, orbit_zero, Polynomial.derivative_one]

end Orbit

variable {k : Type u} [Field k] [CharZero k]

abbrev R (k : Type u) [Field k] := MvPolynomial (Fin 3) k

noncomputable def H (k : Type u) [Field k] (a b c : ℕ) : R k :=
  X 0 ^ (a+2) + X 1 ^ (b+2) + X 2 ^ (c+2)

private theorem deriv_pow {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (x : A) (m : ℕ) :
    D (x ^ (m+1)) = ((m+1 : ℕ) : A) * x^m * D x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x (m+1), D.leibniz]
    change x^(m+1) * D x + x * D (x^(m+1)) =
      ((m+1+1 : ℕ) : A) * x^(m+1) * D x
    rw [ih, pow_succ x m]
    push_cast
    ring

private theorem dvd_deriv_of_square_dvd {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) {q p : A} (h : q*q ∣ p) : q ∣ D p := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨q * D r + 2 * r * D q, ?_⟩
  rw [D.leibniz, D.leibniz]
  change q*q*D r + r*(q * D q + q * D q) = _
  ring

theorem squarefree_pham (a b c : ℕ) : Squarefree (H k a b c) := by
  classical
  let x : R k := X 0
  let y : R k := X 1
  let z : R k := X 2
  let d : Derivation k (R k) (R k) := pderiv (0 : Fin 3)
  have dx : d x = 1 := by simp [d, x]
  have dy : d y = 0 := by norm_num [d, y, MvPolynomial.pderiv_X]
  have dz : d z = 0 := by norm_num [d, z, MvPolynomial.pderiv_X]
  have dH : d (H k a b c) = ((a+2 : ℕ) : R k) * x^(a+1) := by
    change d (x^(a+2) + y^(b+2) + z^(c+2)) = _
    rw [map_add, map_add, deriv_pow d x (a+1), deriv_pow d y (b+1),
      deriv_pow d z (c+1), dx, dy, dz]
    simp only [mul_one, mul_zero, add_zero, show a + 1 + 1 = a + 2 by omega]
  have xnot : ¬ x ∣ H k a b c := by
    rintro ⟨r, hr⟩
    let pt : Fin 3 → k := ![0, 1, 0]
    have hx : eval pt x = 0 := eval_X _
    have hy : eval pt y = 1 := eval_X _
    have hz : eval pt z = 0 := eval_X _
    have he := congrArg (eval pt) hr
    change eval pt (x^(a+2) + y^(b+2) + z^(c+2)) = eval pt (x*r) at he
    simp only [map_add, map_pow, map_mul, hx, hy, hz, zero_pow (by omega : a+2 ≠ 0),
      zero_pow (by omega : c+2 ≠ 0), one_pow, zero_add, add_zero, zero_mul] at he
    exact one_ne_zero he
  have factor (t : R k) : t ≠ 0 → ¬ IsUnit t → ∃ q, Irreducible q ∧ q ∣ t := by
    induction t using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h; exact (h rfl).elim
    | unit t ht => intro _ h; exact (h ht).elim
    | mul t q ht hq ih => exact fun _ _ => ⟨q, hq, dvd_mul_right q t⟩
  intro t ht
  by_contra htunit
  have hH0 : H k a b c ≠ 0 := fun h => xnot (h ▸ dvd_zero x)
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_mul, zero_dvd_iff] at ht
    exact hH0 ht
  obtain ⟨q, hqi, hqt⟩ := factor t ht0 htunit
  have hq2 := (mul_dvd_mul hqt hqt).trans ht
  have hqd := dvd_deriv_of_square_dvd d hq2
  rw [dH] at hqd
  have hc : IsUnit (((a+2 : ℕ) : R k)) := by
    have hu := (isUnit_iff_ne_zero.mpr (by exact_mod_cast (show a+2 ≠ 0 by omega) :
      ((a+2 : ℕ) : k) ≠ 0)).map (C (σ := Fin 3))
    simpa only [map_natCast] using hu
  have hor : q ∣ ((a+2 : ℕ) : R k) ∨ q ∣ x^(a+1) := hqi.prime.dvd_mul.mp hqd
  have hpow := hor.resolve_left (fun h => hqi.not_isUnit (isUnit_of_dvd_unit h hc))
  obtain ⟨v, hv⟩ := hqi.prime.dvd_of_dvd_pow hpow
  have hxirr : Irreducible x := prime_X.irreducible
  have hvu := (hxirr.isUnit_or_isUnit hv).resolve_left hqi.not_isUnit
  have hxq : x ∣ q := by
    obtain ⟨l, hl⟩ := hvu
    refine ⟨↑l⁻¹, ?_⟩
    rw [hv, ← hl, mul_assoc]
    simp
  exact xnot (hxq.trans ((dvd_mul_right q q).trans hq2))

private theorem detecting_prime (F p : R k) (hF : Squarefree F) (hp : ¬ F ∣ p) :
    ∃ J : Ideal (R k), J.IsPrime ∧ F ∈ J ∧ p ∉ J := by
  classical
  let I : Ideal (R k) := Ideal.span {F}
  have hr : p ∉ I.radical := by
    rintro ⟨n, hn⟩
    exact hp (hF.isRadical _ _ (Ideal.mem_span_singleton.mp hn))
  by_contra no
  apply hr
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro J h
  by_contra hpJ
  exact no ⟨J, h.2, h.1 (Ideal.subset_span (Set.mem_singleton F)), hpJ⟩

theorem field_detects (F : R k) (hF : Squarefree F)
    (v : R k ⧸ Ideal.span {F}) (hv : v ≠ 0) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K)
      (f : (R k ⧸ Ideal.span {F}) →+* K), f v ≠ 0 := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨J, hJ, hFJ, hpJ⟩ := detecting_prime F p hF
    (fun h => hv (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)))
  letI : J.IsPrime := hJ
  let B := R k ⧸ J
  let K := FractionRing B
  let g := algebraMap B K
  let π := Ideal.Quotient.mk J
  let emb : k →+* K := (g.comp π).comp MvPolynomial.C
  letI : CharZero K := ⟨by
    intro m n h
    apply (Nat.cast_injective (R := k))
    apply emb.injective
    simpa only [map_natCast] using h⟩
  have hzero : (g.comp π) F = 0 := by
    change g (π F) = 0
    rw [show π F = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hFJ, map_zero]
  let f := Ideal.Quotient.lift (Ideal.span {F}) (g.comp π) (by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hzero, zero_mul])
  refine ⟨K, inferInstance, inferInstance, f, ?_⟩
  change g (π p) ≠ 0
  intro hz
  have h := (IsFractionRing.injective B K) (hz.trans (map_zero g).symm)
  exact hpJ (Ideal.Quotient.eq_zero_iff_mem.mp h)

noncomputable def pham (k : Type u) [Field k] (a : Fin 3 → ℕ) : R k :=
  ∑ j, X j ^ (a j + 2)

private theorem pham_explicit (a : Fin 3 → ℕ) :
    pham k a = H k (a 0) (a 1) (a 2) := by
  first
  | simp [pham, H, Fin.sum_univ_three, add_assoc]
  | simp [pham, H, Fin.sum_univ_succ, add_assoc]

theorem syzygy_at_vertex (a : Fin 3 → ℕ) (U : Fin 3 → R k)
    (h : pham k a ∣ ∑ j, C ((a j + 2 : ℕ) : k) * X j ^ (a j + 1) * U j)
    (i : Fin 3) : MvPolynomial.eval 0 (U i) = 0 := by
  classical
  obtain ⟨q, hq⟩ := h
  let ax : R k →ₐ[k] k[X] :=
    MvPolynomial.aeval (fun j => if j = i then Polynomial.X else 0)
  have axX (j : Fin 3) : ax (X j) = if j = i then Polynomial.X else 0 :=
    MvPolynomial.aeval_X _ _
  have axC (c : k) : ax (C c) = Polynomial.C c := ax.commutes c
  have axis_zero (p : R k) : (ax p).eval 0 = MvPolynomial.eval 0 p := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [axC, Polynomial.eval_C, eval_C]
    | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
    | mul_X f j hf =>
      rw [map_mul, Polynomial.eval_mul, hf, axX, map_mul, eval_X]
      by_cases hj : j = i <;> simp [hj]
  have hH : ax (pham k a) = Polynomial.X ^ (a i + 2) := by
    unfold pham
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_pow, axX, if_pos rfl]
    · intro j _ hj
      rw [map_pow, axX, if_neg hj, zero_pow (by omega)]
    · simp
  have hS : ax (∑ j, C ((a j + 2 : ℕ) : k) * X j ^ (a j + 1) * U j) =
      Polynomial.C ((a i + 2 : ℕ) : k) * Polynomial.X ^ (a i + 1) * ax (U i) := by
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_mul, map_mul, axC, map_pow, axX, if_pos rfl]
    · intro j _ hj
      rw [map_mul, map_mul, map_pow, axX, if_neg hj, zero_pow (by omega), mul_zero, zero_mul]
    · simp
  rw [hq, map_mul, hH] at hS
  have he : Polynomial.C ((a i + 2 : ℕ) : k) * ax (U i) = Polynomial.X * ax q := by
    apply mul_left_cancel₀ (pow_ne_zero (a i + 1) (Polynomial.X_ne_zero : (Polynomial.X : k[X]) ≠ 0))
    calc
      _ = Polynomial.C ((a i + 2 : ℕ) : k) * Polynomial.X ^ (a i + 1) * ax (U i) := by ring
      _ = Polynomial.X ^ (a i + 2) * ax q := hS.symm
      _ = _ := by rw [pow_succ Polynomial.X (a i + 1)]; ring
  have hev := congrArg (Polynomial.eval (0 : k)) he
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, axis_zero] at hev
  exact (mul_eq_zero.mp hev).resolve_left (by exact_mod_cast (show a i + 2 ≠ 0 by omega))

theorem vertex_lifts (a : Fin 3 → ℕ)
    (D : Derivation k (R k ⧸ Ideal.span {pham k a}) (R k ⧸ Ideal.span {pham k a}))
    (U : Fin 3 → R k)
    (hlift : ∀ j, Ideal.Quotient.mk (Ideal.span {pham k a}) (U j) =
      D (Ideal.Quotient.mk (Ideal.span {pham k a}) (X j))) (i : Fin 3) :
    MvPolynomial.eval 0 (U i) = 0 := by
  let π := Ideal.Quotient.mkₐ k (Ideal.span {pham k a})
  have hF : π (pham k a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hs : (∑ j, (π (X j)) ^ (a j + 2)) = 0 := calc
    _ = π (∑ j, X j ^ (a j + 2)) := by simp only [map_sum, map_pow]
    _ = 0 := hF
  apply syzygy_at_vertex a U _ i
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (∑ j, C ((a j + 2 : ℕ) : k) * X j ^ (a j + 1) * U j) = 0
  rw [map_sum]
  have h : (∑ j, D ((π (X j)) ^ (a j + 2))) = 0 := by rw [← map_sum, hs, map_zero]
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_mul, map_pow, deriv_pow D (π (X j)) (a j + 1)]
  have hc : π (C ((a j + 2 : ℕ) : k)) = ((a j + 2 : ℕ) : R k ⧸ Ideal.span {pham k a}) := by
    rw [map_natCast, map_natCast]
  rw [hc, show a j + 1 + 1 = a j + 2 by omega]
  exact congrArg (fun t => ((a j + 2 : ℕ) : R k ⧸ Ideal.span {pham k a}) *
    (π (X j)) ^ (a j + 1) * t) (hlift j)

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

private theorem pair_coprime {S : Type*} [CommRing S]
    (x y z u v w : S) (a b c : ℕ)
    (hu : u*x + v*y + w*z = 1) (he : x^(a+1) + y^(b+1) + z^c = 0) :
    IsCoprime x y := by
  have aux (n : ℕ) : ∃ s t : S, s*x + t*y + (w*z)^n = 1 := by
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

private theorem differential_orbit_stationary
    {A K : Type*} [CommRing A] [Algebra k A] [Field K] [CharZero K]
    (π : R k →ₐ[k] A) (hπ : Function.Surjective π)
    (a b c : ℕ)
    (hs : (b+1)*(c+1) + (c+1)*(a+1) + (a+1)*(b+1) ≤ (a+1)*(b+1)*(c+1))
    (he : π (X 0)^(a+1) + π (X 1)^(b+1) + π (X 2)^(c+1) = 0)
    (D : Derivation k A A)
    (hvertex : ∀ i : Fin 3, ∃ p, π p = D (π (X i)) ∧ MvPolynomial.eval 0 p = 0)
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
  have red (p : R k) : ρ p = ρ (C (MvPolynomial.eval 0 p)) := by
    induction p using MvPolynomial.induction_on with
    | C t => rw [eval_C]
    | add p q hp hq =>
      calc
        _ = ρ p + ρ q := map_add _ _ _
        _ = ρ (C (eval 0 p)) + ρ (C (eval 0 q)) := congrArg₂ (· + ·) hp hq
        _ = _ := by simp only [map_add]
    | mul_X p i hp => simp only [map_mul, hX, eval_X, Pi.zero_apply, map_zero, mul_zero]
  have tangent (i : Fin 3) : (g i).derivative ∈ J := by
    obtain ⟨u,hu,hu0⟩ := hvertex i
    change (E (π (X i))).derivative ∈ J
    rw [hE, ← hu]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ u = 0
    rw [red u, hu0, map_zero, map_zero]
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
  have allp (p : R k) : f (D (π p)) = 0 := by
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

abbrev Cone (k : Type u) [Field k] (a : Fin 3 → ℕ) :=
  R k ⧸ Ideal.span {pham k a}

theorem pham_rigid (a : Fin 3 → ℕ)
    (hs : (a 1+2)*(a 2+2) + (a 2+2)*(a 0+2) + (a 0+2)*(a 1+2) ≤
      (a 0+2)*(a 1+2)*(a 2+2))
    (D : Derivation k (Cone k a) (Cone k a))
    (hnil : ∀ x, ∃ n : ℕ, D^[n] x = 0) (v : Cone k a) : D v = 0 := by
  classical
  by_contra hv
  have hsf : Squarefree (pham k a) := by
    rw [pham_explicit]
    exact squarefree_pham _ _ _
  obtain ⟨K, hK, hK0, f, hf⟩ := field_detects (pham k a) hsf (D v) hv
  letI : Field K := hK
  letI : CharZero K := hK0
  let π := Ideal.Quotient.mkₐ k (Ideal.span {pham k a})
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k _
  choose U hU using fun j : Fin 3 => hπ (D (π (X j)))
  have ht (i : Fin 3) : ∃ p, π p = D (π (X i)) ∧ MvPolynomial.eval 0 p = 0 :=
    ⟨U i, hU i, vertex_lifts a D U hU i⟩
  have he : π (X 0) ^ (a 0+2) + π (X 1) ^ (a 1+2) + π (X 2) ^ (a 2+2) = 0 := calc
    _ = π (H k (a 0) (a 1) (a 2)) := by simp only [H, map_add, map_pow]
    _ = π (pham k a) := congrArg π (pham_explicit a).symm
    _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact hf (differential_orbit_stationary π hπ (a 0+1) (a 1+1) (a 2+1)
    hs he D ht f (Orbit.curve D hnil f) (Orbit.orbit_initial D hnil f)
    (Orbit.orbit_derivative D hnil f) v)

theorem cubic_rigid (D : Derivation ℂ (Cone ℂ (fun _ => 1)) (Cone ℂ (fun _ => 1)))
    (hnil : ∀ x, ∃ n : ℕ, D^[n] x = 0) (v : Cone ℂ (fun _ => 1)) : D v = 0 :=
  pham_rigid (fun _ => 1) (by decide) D hnil v

end PhamRigidity
```
