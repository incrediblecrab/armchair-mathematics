```lean
namespace SixfoldLinearCuts

open MvPolynomial

abbrev Ambient := MvPolynomial (Fin 7) ℂ

private def a : Ambient := X 0 * X 2 - X 1 ^ 2
private def b : Ambient := X 0 * X 3 ^ 2 - 2 * X 1 * X 2 * X 3 + X 2 ^ 3
private def rho : Ambient := X 0 * X 3 - X 1 * X 2

def equation : Ambient := a * X 5 + b * X 6 - X 4 * (1 + rho * X 4)

-- Every nonzero linear form in U,V has the same zero fiber as one of these.
inductive Cut where
  | uZero
  | vEq (c : ℂ)

def linearForm : Cut → Ambient
  | .uZero => X 5
  | .vEq c => X 6 - C c * X 5

def relations (k : Cut) : Ideal Ambient := Ideal.span {equation, linearForm k}
abbrev Fiber (k : Cut) := Ambient ⧸ relations k
private abbrev mk (k : Cut) := Ideal.Quotient.mk (relations k)

private def coeff : Cut → Ambient
  | .uZero => b
  | .vEq c => a + C c * b

private def other : Cut → Ambient
  | .uZero => X 6
  | .vEq _ => X 5

private theorem product_mem (k : Cut) :
    coeff k * other k - X 4 * (1 + rho * X 4) ∈ relations k := by
  let m : Ambient := match k with
    | .uZero => a
    | .vEq _ => b
  have h : coeff k * other k - X 4 * (1 + rho * X 4) =
      equation - m * linearForm k := by
    cases k <;> simp only [coeff, other, equation, m, linearForm] <;> ring
  rw [h]
  apply (relations k).sub_mem
  · exact Ideal.subset_span (by simp)
  · apply (relations k).mul_mem_left
    exact Ideal.subset_span (by simp)

-- An embedded test surface s*v = t*(1+t), on which rho is identically 1.
private def coords {R : Type*} [CommRing R] [Algebra ℂ R]
    (k : Cut) (s t v : R) : Fin 7 → R :=
  match k with
  | .uZero => ![3-s, 2-s, 1, 1, t, 0, v]
  | .vEq c => ![s+1-algebraMap ℂ R c, -1, 1, 0, t, v, algebraMap ℂ R c*v]

private def readPt {R : Type*} [CommRing R] [Algebra ℂ R] (k : Cut) (s t v : R) :
    Ambient →ₐ[ℂ] R := aeval (coords k s t v)

private theorem values {R : Type*} [CommRing R] [Algebra ℂ R] (k : Cut) (s t v : R) :
    readPt k s t v equation = s*v-t*(1+t) ∧
    readPt k s t v (linearForm k) = 0 ∧
    readPt k s t v (coeff k) = s ∧ readPt k s t v (X 4) = t := by
  cases k <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [readPt, coords, equation, linearForm, coeff, a, b, rho, Fin.isValue] <;> ring

private def atPt {R : Type*} [CommRing R] [Algebra ℂ R] (k : Cut) (s t v : R)
    (h : s*v = t*(1+t)) : Fiber k →+* R :=
  Ideal.Quotient.lift _ (readPt k s t v).toRingHom (by
    apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · change readPt k s t v equation = 0
      rw [(values k s t v).1, h, sub_self]
    · exact (values k s t v).2.1)

private def leftPt {R : Type*} [CommRing R] [Algebra ℂ R] (k : Cut) (s : R) :=
  atPt k s 0 0 (by simp)

private def rightPt {R : Type*} [CommRing R] [Algebra ℂ R] (k : Cut) (s : R) :=
  atPt k s (-1) 0 (by simp)

private theorem specialize {k : Cut} (f : Fiber k) (z : ℂ)
    {s t v : Polynomial ℂ} {s' t' v' : ℂ}
    {h : s*v = t*(1+t)} {h' : s'*v' = t'*(1+t')}
    (hs : Polynomial.aeval z s = s') (ht : Polynomial.aeval z t = t')
    (hv : Polynomial.aeval z v = v') :
    Polynomial.aeval z (atPt k s t v h f) = atPt k s' t' v' h' f := by
  subst s'; subst t'; subst v'
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  let j : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval z
  have hh : j.comp (readPt k s t v) = readPt k (j s) (j t) (j v) := by
    apply MvPolynomial.algHom_ext
    intro i
    change j (aeval (coords k s t v) (X i)) = aeval (coords k (j s) (j t) (j v)) (X i)
    rw [aeval_X, aeval_X]
    cases k <;> fin_cases i <;> simp [coords, Fin.isValue]
  exact DFunLike.congr_fun hh p

-- Every factor of coeff takes the same value at the two test points
-- (s,t,v) = (0,0,0) and (0,-1,0). First compare on s ≠ 0, where t is free.
private theorem agree {k : Cut} {f g : Fiber k} (hfg : f*g = mk k (coeff k)) :
    leftPt k (0 : ℂ) f = rightPt k (0 : ℂ) f := by
  have away (z : ℂ) (hz : z ≠ 0) : leftPt k z f = rightPt k z f := by
    let S : Polynomial ℂ := Polynomial.C z
    let T : Polynomial ℂ := Polynomial.X
    let V := Polynomial.C z⁻¹ * T * (1+T)
    have h : S*V = T*(1+T) := by
      dsimp only [S,V]
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul]
    let φ := atPt k S T V h
    have hp : φ f * φ g = Polynomial.C z := by
      rw [← map_mul, hfg]
      exact (values k S T V).2.2.1
    have hn : φ f * φ g ≠ 0 := by rw [hp]; simpa using hz
    have hd := congrArg Polynomial.natDegree hp
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      Polynomial.natDegree_C] at hd
    have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := φ f) (by omega)
    have h₀ : Polynomial.aeval (0:ℂ) (φ f) = leftPt k z f := by
      apply specialize <;> simp [S,T,V]
    have h₁ : Polynomial.aeval (-1:ℂ) (φ f) = rightPt k z f := by
      apply specialize <;> simp [S,T,V]
    rw [← h₀, ← h₁, hc]
    simp
  let L := leftPt k (Polynomial.X : Polynomial ℂ) f
  let M := rightPt k (Polynomial.X : Polynomial ℂ) f
  have hL (z : ℂ) : Polynomial.aeval z L = leftPt k z f := by
    apply specialize <;> simp
  have hM (z : ℂ) : Polynomial.aeval z M = rightPt k z f := by
    apply specialize <;> simp
  have hmul : Polynomial.X*L = Polynomial.X*M := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    by_cases hz : z = 0
    · simp [hz]
    · have he := (hL z).trans ((away z hz).trans (hM z).symm)
      exact congrArg (z * ·) (by simpa using he)
  have he := mul_left_cancel₀ Polynomial.X_ne_zero hmul
  exact (hL 0).symm.trans ((congrArg (Polynomial.aeval (0:ℂ)) he).trans (hM 0))

/-- The zero fiber of any normalized linear form in U,V violates the
divisor-splitting property of a factorial ring. Thus no nonzero linear form
in U,V can be a member of an absolute polynomial coordinate system. -/
theorem sixfold_linear_cut_obstruction (k : Cut) :
    ∃ c t d : Fiber k, c ∣ t*d ∧
      ¬ ∃ f g : Fiber k, f ∣ t ∧ g ∣ d ∧ c = f*g := by
  let c := mk k (coeff k)
  let t := mk k (X 4)
  let d := 1 + mk k rho * t
  refine ⟨c, t, d, ⟨mk k (other k), ?_⟩, ?_⟩
  · have H : mk k (coeff k * other k - X 4 * (1 + rho * X 4)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (product_mem k)
    simp only [map_sub, map_mul, map_add, map_one, sub_eq_zero] at H
    exact H.symm
  · rintro ⟨f,g,⟨i,hi⟩,⟨j,hj⟩,hfg⟩
    let P₀ := leftPt k (0:ℂ)
    let P₁ := rightPt k (0:ℂ)
    have ht₀ : P₀ t = 0 := (values k (0:ℂ) 0 0).2.2.2
    have ht₁ : P₁ t = -1 := (values k (0:ℂ) (-1) 0).2.2.2
    have hc₀ : P₀ c = 0 := (values k (0:ℂ) 0 0).2.2.1
    have hd₀ : P₀ d = 1 := by simp [d,ht₀]
    have hf : P₁ f ≠ 0 := by
      intro H
      have hh := congrArg P₁ hi
      rw [ht₁, map_mul, H, zero_mul] at hh
      norm_num at hh
    have hg : P₀ g ≠ 0 := by
      intro H
      have hh := congrArg P₀ hj
      rw [hd₀, map_mul, H, zero_mul] at hh
      exact one_ne_zero hh
    have hf' : P₀ f ≠ 0 := (agree hfg.symm).trans_ne hf
    exact (mul_ne_zero hf' hg) (by rw [← map_mul, ← hfg, hc₀])

end SixfoldLinearCuts
```
