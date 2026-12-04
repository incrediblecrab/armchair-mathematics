```lean
namespace ReflectionCone

open MvPolynomial

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private theorem leib (D : Derivation ℂ A A) (x y : A) :
    D (x * y) = D x * y + x * D y := by
  simpa only [smul_eq_mul, add_comm, mul_comm] using D.leibniz x y

private theorem iter_add (D : Derivation ℂ A A) (n : ℕ) (x y : A) :
    D^[n] (x + y) = D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem iter_const (D : Derivation ℂ A A) (x y : A)
    (hx : D x = 0) (n : ℕ) : D^[n] (x * y) = x * D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, leib, hx, zero_mul, zero_add,
      Function.iterate_succ_apply']

private theorem top_product (D : Derivation ℂ A A) (i j : ℕ) :
    ∀ x y : A, D^[i+1] x = 0 → D^[j+1] y = 0 →
      ∃ c : ℕ, 0 < c ∧ D^[i+j] (x*y) = c • (D^[i] x * D^[j] y) := by
  induction i generalizing j with
  | zero =>
    intro x y hx _
    refine ⟨1, by decide, ?_⟩
    simpa using iter_const D x y hx j
  | succ i ih =>
    induction j with
    | zero =>
      intro x y _ hy
      refine ⟨1, by decide, ?_⟩
      simpa [mul_comm] using iter_const D y x hy (i+1)
    | succ j jh =>
      intro x y hx hy
      obtain ⟨c, hc, ec⟩ := ih (j+1) (D x) y
        (by simpa only [Function.iterate_succ_apply] using hx) hy
      obtain ⟨d, hd, ed⟩ := jh x (D y) hx
        (by simpa only [Function.iterate_succ_apply] using hy)
      have e₁ : D^[i+j+1] (D x * y) = c • (D^[i+1] x * D^[j+1] y) := by
        simpa only [Nat.add_succ, Nat.succ_add, Function.iterate_succ_apply] using ec
      have e₂ : D^[i+j+1] (x * D y) = d • (D^[i+1] x * D^[j+1] y) := by
        simpa only [Nat.add_succ, Nat.succ_add, Function.iterate_succ_apply] using ed
      refine ⟨c+d, by omega, ?_⟩
      rw [show i.succ + j.succ = (i+j+1)+1 by omega, Function.iterate_succ_apply,
        leib, iter_add, e₁, e₂, add_nsmul]

private theorem last_iter (D : Derivation ℂ A A) (h : ∀ r : A, ∃ n : ℕ, D^[n] r = 0)
    {r : A} (hr : r ≠ 0) : ∃ i : ℕ, D^[i] r ≠ 0 ∧ D^[i+1] r = 0 := by
  classical
  have he : D^[Nat.find (h r)] r = 0 := Nat.find_spec (h r)
  cases hd : Nat.find (h r) with
  | zero => rw [hd] at he; exact (hr he).elim
  | succ i =>
    exact ⟨i, Nat.find_min (h r) (by omega : i < Nat.find (h r)), hd ▸ he⟩

private theorem dead (D : Derivation ℂ A A) {r : A} {i j : ℕ}
    (hi : D^[i] r = 0) (hij : i ≤ j) : D^[j] r = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact hi
  | succ d ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, map_zero]

variable [IsDomain A] [CharZero A]

private theorem top_ne (D : Derivation ℂ A A) {i j : ℕ} {u v : A}
    (hui : D^[i] u ≠ 0) (hu : D^[i+1] u = 0)
    (hvj : D^[j] v ≠ 0) (hv : D^[j+1] v = 0) : D^[i+j] (u*v) ≠ 0 := by
  obtain ⟨c, hc, he⟩ := top_product D i j u v hu hv
  rw [he, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (mul_ne_zero hui hvj)

theorem kill_of_dvd (D : Derivation ℂ A A) (h : ∀ r : A, ∃ n : ℕ, D^[n] r = 0)
    {u : A} (hu : u ∣ D u) : D u = 0 := by
  by_contra hn
  obtain ⟨v, hv⟩ := hu
  have h₁ : u ≠ 0 := by rintro rfl; exact hn (map_zero D)
  have h₂ : v ≠ 0 := fun e => hn (by rw [hv, e, mul_zero])
  obtain ⟨i, hi, hi'⟩ := last_iter D h h₁
  obtain ⟨j, hj, hj'⟩ := last_iter D h h₂
  apply top_ne D hi hi' hj hj'
  rw [← hv, ← Function.iterate_succ_apply]
  exact dead D hi' (by omega)

theorem kill_of_factor (D : Derivation ℂ A A) (h : ∀ r : A, ∃ n : ℕ, D^[n] r = 0)
    {u t : A} (ht : t ≠ 0) (hdt : D t = 0) (hu : u ∣ t) : D u = 0 := by
  obtain ⟨v, rfl⟩ := hu
  obtain ⟨i, hi, hi'⟩ := last_iter D h (left_ne_zero_of_mul ht)
  obtain ⟨j, hj, hj'⟩ := last_iter D h (right_ne_zero_of_mul ht)
  have hn : ¬ 1 ≤ i+j :=
    fun e => top_ne D hi hi' hj hj' (dead D (i := 1) hdt e)
  have ei : i = 0 := by omega
  subst i
  exact hi'

theorem commuting_LND_zero
    (q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (s : A →ₐ[ℂ] A)
    (sx : s (q (X 0)) = q (X 0)) (sy : s (q (X 1)) = q (X 1))
    (sz : s (q (X 2)) = -q (X 2)) (hz : q (X 2) ≠ 0)
    (a d : ℕ) (ha : 0 < a) (rel : q (X 2) ^ d = q (X 0) ^ a * q (X 1))
    (D : Derivation ℂ A A) (h : ∀ r : A, ∃ n : ℕ, D^[n] r = 0)
    (comm : ∀ r : A, s (D r) = D (s r)) : ∀ r : A, D r = 0 := by
  let z := q (X 2)
  let J : Ideal A := Ideal.span {z}
  let p := Ideal.Quotient.mkₐ ℂ J
  have pz : p z = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton z))
  have eq : (p.comp s).comp q = p.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact congrArg p sx
    · exact congrArg p sy
    · change p (s z) = p z
      rw [show s z = -z from sz, map_neg, pz, neg_zero]
  have fixed (r : A) : p (s r) = p r := by
    obtain ⟨f, rfl⟩ := hq r
    exact DFunLike.congr_fun eq f
  have odd : s (D z) = -D z := (comm z).trans (by rw [show s z = -z from sz, map_neg])
  have he := fixed (D z)
  rw [odd, map_neg] at he
  have two : (2 : ℂ) • p (D z) = 0 := by
    rw [show (2 : ℂ) = 1+1 by norm_num, add_smul, one_smul]
    exact (congrArg (fun w => w + p (D z)) he.symm).trans (neg_add_cancel _)
  have pDz : p (D z) = 0 := (smul_eq_zero.mp two).resolve_left (by norm_num)
  have Dz := kill_of_dvd D h (u := z)
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp pDz))
  have hp (j : ℕ) : D (z^j) = 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, leib, Dz, ih, zero_mul, mul_zero, zero_add]
  have fac (u : A) (hu : u ∣ q (X 0)^a * q (X 1)) : D u = 0 :=
    kill_of_factor D h (pow_ne_zero d hz) (hp d) (rel.symm ▸ hu)
  have dx : D (q (X 0)) = 0 := by
    cases a with
    | zero => omega
    | succ a => exact fac _ ⟨q (X 0)^a * q (X 1), by rw [pow_succ]; ring⟩
  have dy := fac _ (dvd_mul_left (q (X 1)) (q (X 0)^a))
  have gen (i : Fin 3) : D (q (X i)) = 0 := by fin_cases i <;> assumption
  intro r
  obtain ⟨f, rfl⟩ := hq r
  induction f using MvPolynomial.induction_on with
  | C c => exact (congrArg D (q.commutes c)).trans (D.map_algebraMap c)
  | add f g hf hg => rw [map_add, map_add, hf, hg, zero_add]
  | mul_X f i hf => rw [map_mul, leib, hf, gen, zero_mul, mul_zero, zero_add]

end ReflectionCone

#check Submodule.mapQ
#check Submodule.mapQ_apply
#check Submodule.Quotient.induction_on
#check Submodule.Quotient.mk_eq_zero
#check LinearMap.codRestrict
```
