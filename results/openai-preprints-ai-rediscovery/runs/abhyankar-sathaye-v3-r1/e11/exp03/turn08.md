REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The proposed diagnostic is decisive for the specified family: over \(\mathbb C(U,V)\), the order-12 Padé reconstruction with numerator and denominator degrees at most three succeeds **if and only if \(c=0\)**. When \(c\ne0\), the obstruction is already visible at order 7, and a separate degree argument rules out a rational inverse of *any* degree.

### Exact reconstruction

Write \(x(T)=V\sum_{k\ge0}m_kT^k\) and \(b=cV\). Substituting in \(V=(1+aT)x+cTx^2\) determines the jet uniquely:
\[
m_0=1,\qquad m_k=-a m_{k-1}-b\sum_{i=0}^{k-1}m_i m_{k-1-i}.
\]
The computation used this recurrence through \(k=12\). If \(Q=\sum_{j=0}^3q_jT^j\), \(\deg P\le3\), and \(Qx-P\equiv0\bmod T^{13}\), the coefficients in degrees \(4,\ldots,7\) give four homogeneous equations for the \(q_j\). After dividing each row by \(V\), their determinant, computed exactly, is
\[
\det(m_{k-j})_{4\le k\le7,\;0\le j\le3}
=b^6(a+b)^{10}=(cV)^6(a+cV)^{10}.
\]
For \(c\ne0\) this is nonzero because \(V\) is an indeterminate. Thus \(Q=0\), contradicting \(q_0=1\). This is a certificate of failure, not a failure to guess a candidate from a short jet.

For \(c=0\), the reduced answer is \(P=V,\ Q=1+aT\). The jet congruence and both rational compositions were verified exactly. For \(c\ne0\), view \(v(x)=(1+aT)x+cTx^2\) over \(\mathbb C(U,T)\). If \(x=p(v)/q(v)\), then \(p(v)=xq(v)\ne0\); taking degrees in \(x\) gives \(2\deg p=1+2\deg q\), impossible. Thus increasing the Padé budget cannot repair this lift. In contrast, replacing \(V\) by \(V-cTx^2\) preserves the residue modulo \(T\) and restores birationality. If \(a\ne0\), the inverse still has the nonconstant denominator \(1+aT\). These are two distinct obstructions, even though \(F=z\) itself is a coordinate.

### Why the general contact bound is \(B(B\deg F+1)\)

Here is a paper justification, specifying what \(B\) bounds. Choose polynomial lifts \(b_1,\ldots,b_{n-1}\) of the quotient variables. Set \(K=\mathbb C(U_1,\ldots,U_{n-1})\) and
\[
S=K[z_1,\ldots,z_n]/(b_1-U_1,\ldots,b_{n-1}-U_{n-1}),\qquad t=F\in S.
\]
Let \(B\) bound the degree of the projective closure of this generic curve. One may take \(B=\prod_i\deg b_i\).

1. **The slice and its jets.** The \(b_i\) are algebraically independent since their residues are the quotient variables. Hence \(S\) is a localization of \(\mathbb C[z_1,\ldots,z_n]\), and is an integral affine curve over \(K\) by transcendence degree. The product bound follows by successive Bézout inequalities: after imposing any prefix of the equations \(b_i-U_i\), the ring is still a localization of a polynomial ring with the remaining parameters independent. Thus each next equation cuts properly; components at infinity need not be counted toward the degree of the affine closure. Also \(S/(t)=K\) and \(t\ne0\). For every \(k\ge1\), the map \(K[T]/(T^k)\to S/(t^k)\), \(T\mapsto t\), is an isomorphism. Surjectivity follows by repeatedly subtracting the residue in \(K\) and dividing by \(t\). For injectivity, cancel the lowest power of \(t\) in a putative nonzero relation of degree \(<k\), then reduce modulo \(t\): its lowest nonzero coefficient would vanish. The same argument shows \(t\) is transcendental over \(K\).

2. **Why degree \(B\) suffices for the candidates.** Suppose \(z_i=P(t)/Q(t)\), in reduced form over \(K\). If \(z_i\in K\), constant numerator and denominator suffice. Otherwise,
   \[
   \max(\deg P,\deg Q)=[K(t):K(z_i)]\le[\operatorname{Frac}S:K(z_i)]\le B.
   \]
   The first equality follows because \(P(T)-WQ(T)\) is irreducible over \(K(W)\): it is linear in \(W\), and a factor independent of \(W\) would divide both \(P\) and \(Q\). The last inequality is the degree bound for the generic hyperplane section \(z_i=W\): its affine coordinate algebra over \(K(W)\) is the function field of the curve, of dimension at most its projective degree. Finally \(Q(0)\ne0\): reducing \(Q(t)z_i=P(t)\) modulo \(t\) would otherwise give \(P(0)=0\), contradicting coprimality. Thus normalization to \(Q(0)=1\) loses no inverse.

3. **Why the jet test is exact.** Put \(d=\deg F\), \(N=B(Bd+1)\). For a candidate with \(\deg P,\deg Q\le B\), let
   \[
   g=z_iQ(F)-P(F)\in S.
   \]
   It has an ambient polynomial representative of degree at most \(Bd+1\). If \(g\ne0\), its zero scheme on the affine curve has length at most \(B(Bd+1)\): homogenize the representative and intersect with the projective curve. The hypersurface does not contain the curve, so Bézout bounds the length, including multiplicities; discarding points at infinity can only decrease it. A nonzero constant gives length zero. But a match **through order \(N\)** means \(g=0\) in \(S/(t^{N+1})\). Then \(S/(g)\) surjects onto \(K[T]/(T^{N+1})\), of dimension \(N+1\), a contradiction. Hence \(g=0\) exactly.

Consequently, solving the bounded linear equations over \(K\) for each \(z_i\) decides whether **this chosen lift** is birational: all coordinates pass precisely when \(\operatorname{Frac}S=K(t)\). The geometric Bézout inequality in this argument was not formalized. The Lean results below prove the jet-length contradiction given the length bound, and an alternative exactness test given an irreducible elimination relation with bounded bidegrees.

### Checked Lean results

The following proof text is from successful turns 4–7, omitting unused tactic alternatives and `#check` commands. No `sorry` was used in these lemmas; no separate axiom audit was performed.

```lean
open scoped Polynomial

noncomputable def padeClear {K : Type*} [Field K] (m : ℕ)
    (h : ℕ → K[X]) (P Q : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)

theorem padeClear_natDegree {K : Type*} [Field K] (A B m : ℕ)
    (h : ℕ → K[X]) (P Q : K[X])
    (hh : ∀ i ≤ m, (h i).natDegree ≤ A)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B) :
    (padeClear m h P Q).natDegree ≤ A + B * m := by
  classical
  have term (i : ℕ) (hi : i ≤ m) :
      (h i * P ^ i * Q ^ (m - i)).natDegree ≤ A + B * m := by
    have hs : i + (m - i) = m := by omega
    calc
      _ ≤ (h i * P ^ i).natDegree + (Q ^ (m - i)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (h i).natDegree + (P ^ i).natDegree + (Q ^ (m - i)).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ = (h i).natDegree + i * P.natDegree + (m - i) * Q.natDegree := by
        simp only [Polynomial.natDegree_pow]
      _ ≤ A + i * B + (m - i) * B :=
        Nat.add_le_add (Nat.add_le_add (hh i hi) (Nat.mul_le_mul_left i hp))
          (Nat.mul_le_mul_left (m - i) hq)
      _ = A + B * m := by
        rw [Nat.add_assoc, ← Nat.add_mul, hs, Nat.mul_comm m B]
  have sums (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ m) :
      (∑ i ∈ s, h i * P ^ i * Q ^ (m - i)).natDegree ≤ A + B * m := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (term i (hs i (Finset.mem_insert_self _ _)))
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)))
  exact sums _ (fun i hi => by
    have := Finset.mem_range.mp hi
    omega)

theorem padeClear_exact_of_bezout_contact {K : Type*} [Field K] (B d : ℕ)
    (h : ℕ → K[X]) (P Q : K[X])
    (hh : ∀ i ≤ B * d, (h i).natDegree ≤ B)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B)
    (hc : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣
      padeClear (B * d) h P Q) :
    padeClear (B * d) h P Q = 0 := by
  by_contra hn
  have hhi := Polynomial.natDegree_le_of_dvd hc hn
  have hlo := padeClear_natDegree B B (B * d) h P Q hh hp hq
  have hx : ((Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1)).natDegree =
      B * (B * d + 1) + 1 := by simp
  rw [hx] at hhi
  have he : B * (B * d + 1) = B + B * (B * d) := by ring
  omega

theorem padeClear_dvd_of_jet {K : Type*} [Field K] (m : ℕ)
    (h : ℕ → K[X]) (P Q J D : K[X])
    (hmatch : D ∣ P - Q * J)
    (hrel : D ∣ ∑ i ∈ Finset.range (m + 1), h i * J ^ i) :
    D ∣ padeClear m h P Q := by
  classical
  let π := Ideal.Quotient.mk (Ideal.span {D})
  have ker (p : K[X]) : π p = 0 ↔ D ∣ p :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hP := (ker _).mpr hmatch
  rw [map_sub, map_mul, sub_eq_zero] at hP
  apply (ker _).mp
  calc
    π (padeClear m h P Q) =
        ∑ i ∈ Finset.range (m + 1), π (h i) * π J ^ i * π Q ^ m := by
      unfold padeClear
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hs : i + (m - i) = m := by omega
      simp only [map_mul, map_pow, hP, mul_pow]
      calc
        π (h i) * (π Q ^ i * π J ^ i) * π Q ^ (m - i) =
            π (h i) * π J ^ i * (π Q ^ i * π Q ^ (m - i)) := by ring
        _ = _ := by rw [← pow_add, hs]
    _ = π (∑ i ∈ Finset.range (m + 1), h i * J ^ i) * π Q ^ m := by
      rw [map_sum, Finset.sum_mul]
      simp only [map_mul, map_pow]
    _ = 0 := by rw [(ker _).mpr hrel, zero_mul]

theorem pade_exact_of_bounded_jet {K : Type*} [Field K] (B d : ℕ)
    (h : ℕ → K[X]) (P Q J : K[X])
    (hh : ∀ i ≤ B * d, (h i).natDegree ≤ B)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B)
    (hmatch : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣ P - Q * J)
    (hrel : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣
      ∑ i ∈ Finset.range (B * d + 1), h i * J ^ i) :
    padeClear (B * d) h P Q = 0 :=
  padeClear_exact_of_bezout_contact B d h P Q hh hp hq
    (padeClear_dvd_of_jet (B * d) h P Q J _ hmatch hrel)

open Polynomial in
theorem pade_no_rational_inverse_of_degree {K : Type*} [Field K]
    (v : K[X]) (hv : 2 ≤ v.natDegree) :
    ¬ ∃ P Q : K[X], Q.comp v ≠ 0 ∧ P.comp v = X * Q.comp v := by
  rintro ⟨P, Q, hq, he⟩
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul Polynomial.X_ne_zero hq,
    Polynomial.natDegree_X, Polynomial.natDegree_comp] at hd
  by_cases hh : P.natDegree ≤ Q.natDegree
  · have := Nat.mul_le_mul_right v.natDegree hh
    omega
  · have hh' := Nat.mul_le_mul_right v.natDegree
      (show Q.natDegree + 1 ≤ P.natDegree by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh'
    omega

open Polynomial in
theorem pade_quadratic_inverse_iff {K : Type*} [Field K] (l c : K) (hl : l ≠ 0) :
    (∃ P Q : K[X], Q.comp (C c * X ^ 2 + C l * X) ≠ 0 ∧
      P.comp (C c * X ^ 2 + C l * X) = X * Q.comp (C c * X ^ 2 + C l * X)) ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    apply (pade_no_rational_inverse_of_degree _ ?_) h
    have h₂ : (C c * X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc)
        (pow_ne_zero 2 Polynomial.X_ne_zero)]
      simp
    have h₁ : (C l * X).natDegree = 1 := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hl) Polynomial.X_ne_zero]
      simp
    have hd := Polynomial.natDegree_sub_le (C c * X ^ 2 + C l * X) (C l * X)
    rw [add_sub_cancel_right, h₂, h₁] at hd
    omega
  · rintro rfl
    refine ⟨X, C l, ?_, ?_⟩
    · rw [Polynomial.C_comp]
      exact Polynomial.C_ne_zero.mpr hl
    · simpa only [map_zero, zero_mul, zero_add, Polynomial.X_comp, Polynomial.C_comp]
        using (mul_comm (C l : K[X]) X)

theorem pade_jet_length {K R J : Type*} [Field K] [CommRing R] [Algebra K R]
    [CommRing J] [Algebra K J] (g : R)
    [FiniteDimensional K (R ⧸ Ideal.span {g})]
    (j : R →ₐ[K] J) (hs : Function.Surjective j) (hz : j g = 0) :
    Module.finrank K J ≤ Module.finrank K (R ⧸ Ideal.span {g}) := by
  let I := Ideal.span {g}
  have kills (r : R) (hr : r ∈ I) : j r = 0 := by
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hr
    rw [hv, map_mul, hz, zero_mul]
  let l := Ideal.Quotient.liftₐ I j kills
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨r, rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk I r, DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I j kills) r⟩
  exact l.toLinearMap.finrank_le_finrank_of_surjective hl

open Polynomial in
theorem pade_trunc_finrank (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (K[X] ⧸ Ideal.span {(X : K[X]) ^ n}) = n := by
  change Module.finrank K (AdjoinRoot ((X : K[X]) ^ n)) = n
  have hn : (X : K[X]) ^ n ≠ 0 := pow_ne_zero _ X_ne_zero
  simpa using (AdjoinRoot.powerBasis hn).finrank

open Polynomial in
theorem pade_exact_of_slice_length {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (N : ℕ) (t g : R)
    (j : R →ₐ[K] (K[X] ⧸ Ideal.span {(X : K[X]) ^ (N+1)}))
    (ht : j t = Ideal.Quotient.mk _ X) (hz : j g = 0)
    (hbez : g ≠ 0 → FiniteDimensional K (R ⧸ Ideal.span {g}) ∧
      Module.finrank K (R ⧸ Ideal.span {g}) ≤ N) : g = 0 := by
  by_contra hn
  obtain ⟨hfd, hbound⟩ := hbez hn
  letI : FiniteDimensional K (R ⧸ Ideal.span {g}) := hfd
  let I := Ideal.span {(X : K[X]) ^ (N+1)}
  let π := Ideal.Quotient.mkₐ K I
  have he : j.comp (Polynomial.aeval t) = π := by
    apply Polynomial.algHom_ext
    change j (Polynomial.aeval t X) = π X
    rwa [Polynomial.aeval_X]
  have hs : Function.Surjective j := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
    exact ⟨Polynomial.aeval t p, DFunLike.congr_fun he p⟩
  have h := pade_jet_length g j hs hz
  rw [pade_trunc_finrank] at h
  omega

open Polynomial in
theorem pade_identify_rational_root {K L : Type*} [Field K] [Field L] [Algebra K L]
    (H : K[X]) (hi : Irreducible H) (r : K) (x : L)
    (hr : H.IsRoot r) (hx : Polynomial.aeval x H = 0) :
    x = algebraMap K L r := by
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hu := (hi.isUnit_or_isUnit hs).resolve_left (Polynomial.not_isUnit_X_sub_C r)
  have hc : Polynomial.aeval x (C r) = algebraMap K L r := (Polynomial.aeval x).commutes r
  rw [hs, map_mul, map_sub, Polynomial.aeval_X, hc] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (hu.map (Polynomial.aeval x)).ne_zero)

open Polynomial in
theorem pade_identify_from_cleared_relation
    {R K L : Type*} [CommRing R] [Field K] [Field L] [Algebra K L]
    (f : R →+* K) (m : ℕ) (h : ℕ → R) (P Q : R) (hq : f Q ≠ 0)
    (H : K[X]) (hH : H = ∑ i ∈ Finset.range (m + 1), C (f (h i)) * X ^ i)
    (hi : Irreducible H) (x : L) (hx : Polynomial.aeval x H = 0)
    (hclear : (∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)) = 0) :
    x * algebraMap K L (f Q) = algebraMap K L (f P) := by
  let r := f P / f Q
  have hr : r * f Q = f P := div_mul_cancel₀ _ hq
  let e := Polynomial.evalRingHom r
  have eC (c : K) : e (C c) = c := Polynomial.eval_C
  have eX : e X = r := Polynomial.eval_X
  have he := congrArg f hclear
  rw [map_sum, map_zero] at he
  have hprod : e H * f Q ^ m = 0 := by
    rw [hH, map_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl ?_).trans he
    intro i hi'
    have hlt := Finset.mem_range.mp hi'
    have hs : i + (m - i) = m := by omega
    have hpow : f Q ^ i * f Q ^ (m - i) = f Q ^ m := by rw [← pow_add, hs]
    calc
      e (C (f (h i)) * X ^ i) * f Q ^ m = (f (h i) * r ^ i) * f Q ^ m := by
        rw [map_mul, map_pow, eC, eX]
      _ = f (h i) * (r * f Q) ^ i * f Q ^ (m - i) := by
        rw [← hpow, mul_pow]
        ring
      _ = f (h i * P ^ i * Q ^ (m - i)) := by rw [hr]; simp only [map_mul, map_pow]
  have hroot : H.IsRoot r := (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero _ hq)
  rw [pade_identify_rational_root H hi r x hroot hx, ← map_mul, hr]

theorem pade_endpoint_divisibility {R : Type*} [CommRing R]
    (m : ℕ) (h : ℕ → R) (P Q : R) (hpq : IsCoprime P Q)
    (he : (∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)) = 0) :
    P ∣ h 0 ∧ Q ∣ h m := by
  classical
  let π (d : R) := Ideal.Quotient.mk (Ideal.span {d})
  have kill (d : R) : π d d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d))
  have strip (d a u z : R) (hu : π d u * π d a = 1)
      (hz : π d z * π d a ^ m = 0) : d ∣ z := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π d z = 0
    calc
      π d z = π d z * (π d u * π d a) ^ m := by rw [hu, one_pow, mul_one]
      _ = (π d z * π d a ^ m) * π d u ^ m := by rw [mul_pow]; ring
      _ = 0 := by rw [hz, zero_mul]
  have endpoint (d : R) (i : ℕ) (hi : i ≤ m)
      (hz : ∀ j ∈ Finset.range (m + 1), j ≠ i →
        π d (h j) * π d P ^ j * π d Q ^ (m - j) = 0) :
      π d (h i) * π d P ^ i * π d Q ^ (m - i) = 0 := by
    have e := congrArg (π d) he
    simp only [map_sum, map_mul, map_pow, map_zero] at e
    have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single i hz (fun hn => (hn hi').elim)] at e
    exact e
  obtain ⟨u, v, huv⟩ := hpq
  constructor
  · have hu := congrArg (π P) huv
    simp only [map_add, map_mul, kill, mul_zero, zero_add, map_one] at hu
    apply strip P Q v (h 0) hu
    have hz := endpoint P 0 (Nat.zero_le m) (by
      intro j _ hj
      rw [kill, zero_pow hj, mul_zero, zero_mul])
    simpa only [pow_zero, mul_one, Nat.sub_zero] using hz
  · have hu := congrArg (π Q) huv
    simp only [map_add, map_mul, kill, mul_zero, add_zero, map_one] at hu
    apply strip Q P u (h m) hu
    have hz := endpoint Q m le_rfl (by
      intro j hj hjm
      have := Finset.mem_range.mp hj
      have hn : m - j ≠ 0 := by omega
      rw [kill, zero_pow hn, mul_zero])
    simpa only [Nat.sub_self, pow_zero, mul_one] using hz

theorem pade_rational_root_degree_budget {K : Type*} [Field K]
    (B m : ℕ) (h : ℕ → K[X]) (P Q : K[X]) (hpq : IsCoprime P Q)
    (h0 : h 0 ≠ 0) (hm : h m ≠ 0)
    (hh : ∀ i ≤ m, (h i).natDegree ≤ B)
    (he : (∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)) = 0) :
    P.natDegree ≤ B ∧ Q.natDegree ≤ B := by
  obtain ⟨hp, hq⟩ := pade_endpoint_divisibility m h P Q hpq he
  exact ⟨(Polynomial.natDegree_le_of_dvd hp h0).trans (hh 0 (Nat.zero_le m)),
    (Polynomial.natDegree_le_of_dvd hq hm).trans (hh m le_rfl)⟩

theorem pade_denominator_nonzero_at_origin {K L : Type*} [Field K]
    [CommRing L] [Nontrivial L] (f : K →+* L) (P Q : K[X])
    (hpq : IsCoprime P Q) (w : L) (hres : f (P.eval 0) = w * f (Q.eval 0)) :
    Q.eval 0 ≠ 0 := by
  intro hn
  have hp : P.eval 0 = 0 := by
    apply f.injective
    simpa only [hn, map_zero, mul_zero] using hres
  obtain ⟨u, v, h⟩ := hpq
  have e := congrArg (Polynomial.eval (0 : K)) h
  exact zero_ne_one (by simpa only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, hp, hn, mul_zero, add_zero] using e)
```

**Remaining obstruction:** the test can reject a proposed lift before any work on its denominators. It does not show that every \(F\) satisfying `QuotientIsPolynomialRing` admits a lift that passes, or that a passing lift can be changed to one with polynomial inverse.
