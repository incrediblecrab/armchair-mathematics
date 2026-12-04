REPORT:

Neither `answer_P` nor `answer_notP` was proved. The verified result is a **single-chart certificate for `IsCoordinate`**: if a chart gives inverse formulas for the ambient variables with a common denominator \(d(F)\), and its coordinates remain algebraically independent modulo \(F-c\) at every root \(c\) of \(d\), then \(F\) is a coordinate. This includes roots of arbitrary multiplicity.

**Why the certificate works.** Write \(A=\mathbb C[U_1,\ldots,U_m]\), let \(b:A\to R\) send \(U_j\) to the chart coordinates, and let \(E:A[T]\to R\) extend \(b\) by \(T\mapsto F\). For \(a\in A\), suppose \(A\to R/(F-b(a))\) is injective. If \(F-b(a)\mid E(p)\), then reduction modulo \(F-b(a)\) gives \(b(p(a))=0\) in the quotient. Injectivity gives \(p(a)=0\), so \(T-a\mid p\). The reverse implication follows by applying \(E\). If \(F-b(a)\ne0\), cancellation in the domain \(R\) now removes one factor from both sides of an inverse formula. Iterating removes the entire list of factors, including repetitions. Thus every ambient variable belongs to the range of \(E\). Identifying \(A[T]\) with the ambient polynomial ring gives a surjective endomorphism; Noetherianity makes it injective, and it sends the distinguished variable to \(F\).

**Chart-switching test.** For \(t=F=z-xy\), exact substitution checked both compositions of each chart with its inverse. Elimination checked the generic fiber and the fibers at \(0,1\).

| Chart \((u,v)\) | Inverse \((x,y,z)\) | Exceptional residue kernel |
|---|---|---|
| \((x,ty)\) on \(D(t)\) | \((u,v/t,t+uv/t)\) | \((v)\) at \(t=0\) |
| \(((t-1)x,y)\) on \(D(t-1)\) | \((u/(t-1),v,t+uv/(t-1))\) | \((u)\) at \(t=1\) |

There are no other exceptional fibers: eliminating \(z\) on \(t=c\) leaves \(\mathbb C[x,y]\), and the displayed residue coordinates just scale \(y\) by \(c\) or \(x\) by \(c-1\). The opens cover since \(t-(t-1)=1\). The overlap transition is \((u,v)\mapsto((t-1)u,v/t)\). Dividing the first chart’s \(v\) by \(t\), or the second chart’s \(u\) by \(t-1\), gives the same global chart \((x,y)\).

**What failed.** There is also a one-step repair when the residue relation is a graph. Suppose \(u-b(f)=b(\pi)y\), \(b(\pi)\ne0\), and \(b(\pi)\mid b(s)\Rightarrow\pi\mid s\). If \(p(u)=b(\pi)r\), write \(p(T)=p(f)+(T-f)q(T)\), with coefficients evaluated through \(b\). Then \(b(\pi)\mid b(p(f))\), hence \(p(f)=\pi s\). Cancellation gives \(r=b(s)+yq(u)\). Conversely, evaluating \(\pi s+(T-f)q(T)\) at \(u\) gives \(b(\pi)r\). Lean accepted this equivalence as `chart_graph_division`. Mathematically the repaired polynomial is \(s+Tq(f+\pi T)\); the separate Lean corollary `chart_repair_graph` did **not** compile because its last rewrites did not match the two coercions of `b` to a ring homomorphism.

The line is useful for **checking proposed charts**, but the quotient hypothesis has not produced one. Even for \(F=t\) in \(\mathbb C[t,x]\), the lift \(x+tx^2\) of the zero-fiber coordinate \(x\) is not a generic coordinate: over \(\mathbb C(t)\), every nonconstant polynomial in that lift has even \(x\)-degree. Neither existence of a generic chart nor existence of repairs at all its bad roots follows from the certificate. No general local-to-global patching theorem was formalized in this run.

**Lean text.** The first four declarations compiled together without `sorry` in turn 3. The fifth elaborated in turn 5 before the failing corollary. No separate axiom audit was performed.

```lean
open scoped Polynomial

theorem chart_linear_dvd_iff
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (a : A)
    (hind : Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b))
    (p : A[X]) :
    F - b a ∣ Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p ↔
      Polynomial.X - Polynomial.C a ∣ p := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hC (s : A) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hL : E (Polynomial.X - Polynomial.C a) = F - b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have forward {u : A[X]} (hu : Polynomial.X - Polynomial.C a ∣ u) :
      F - b a ∣ E u := by
    obtain ⟨v, hv⟩ := hu
    exact ⟨E v, by rw [hv, map_mul, hL]⟩
  change F - b a ∣ E p ↔ _
  refine ⟨fun hp => ?_, forward⟩
  have hs : Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (p.eval a) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (p - Polynomial.C (p.eval a)).eval a = 0
    simp
  have hc : F - b a ∣ b (p.eval a) := by
    simpa only [map_sub, hC, sub_sub_cancel] using dvd_sub hp (forward hs)
  let q := Ideal.Quotient.mkₐ k (Ideal.span {F - b a})
  have hz : (q.comp b) (p.eval a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hc)
  apply Polynomial.dvd_iff_isRoot.mpr
  change p.eval a = 0
  apply hind
  change (q.comp b) (p.eval a) = (q.comp b) 0
  rwa [map_zero]

theorem chart_cancel_linear_power
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (a : A) (hn : F - b a ≠ 0)
    (hind : Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b))
    (m : ℕ) (r : R) (p : A[X])
    (hp : (F - b a)^m * r = Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p) :
    ∃ v : A[X], p = (Polynomial.X - Polynomial.C a)^m * v ∧
      r = Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) v := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hL : E (Polynomial.X - Polynomial.C a) = F - b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  change (F - b a)^m * r = E p at hp
  change ∃ v : A[X], p = _ * v ∧ r = E v
  induction m generalizing p with
  | zero =>
    rw [pow_zero, one_mul] at hp
    exact ⟨p, by rw [pow_zero, one_mul], hp⟩
  | succ m ih =>
    have hm : (F - b a) * ((F - b a)^m * r) = E p := by
      rwa [← mul_assoc, ← pow_succ']
    obtain ⟨u, hu⟩ := (chart_linear_dvd_iff b F a hind p).mp ⟨_, hm.symm⟩
    rw [hu, map_mul, hL] at hm
    obtain ⟨v, hv, hr⟩ := ih u (mul_left_cancel₀ hn hm)
    exact ⟨v, by rw [hu, hv, ← mul_assoc, ← pow_succ'], hr⟩

theorem chart_cancel_roots
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (l : List A) :
    (∀ a ∈ l, F - b a ≠ 0 ∧
      Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b)) →
    ∀ r : R, (l.map (fun a => F - b a)).prod * r ∈
        (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range →
      r ∈ (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range := by
  induction l with
  | nil =>
    intro _ r hr
    simpa only [List.map_nil, List.prod_nil, one_mul] using hr
  | cons a l ih =>
    intro hall r hr
    apply ih (fun d hd => hall d (List.mem_cons_of_mem _ hd)) r
    obtain ⟨hn, hind⟩ := hall a (by simp)
    obtain ⟨p, hp⟩ := hr
    let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
    change E p = ((a :: l).map (fun d => F - b d)).prod * r at hp
    rw [List.map_cons, List.prod_cons, mul_assoc] at hp
    have he : (F - b a)^1 * ((l.map (fun d => F - b d)).prod * r) = E p := by
      rw [pow_one]
      exact hp.symm
    obtain ⟨v, _, hv⟩ := chart_cancel_linear_power b F a hn hind 1 _ p he
    exact ⟨v, hv.symm⟩

open MvPolynomial

theorem isCoordinate_of_single_chart {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (l : List (MvPolynomial (Fin m) ℂ))
    (hres : ∀ a ∈ l, F - b a ≠ 0 ∧
      Function.Injective ((Ideal.Quotient.mkₐ ℂ (Ideal.span {F - b a})).comp b))
    (hinv : ∀ i : Fin (m + 1), (l.map (fun a => F - b a)).prod * X i ∈
      (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range) :
    IsCoordinate (m + 1) F := by
  classical
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hX (i : Fin (m + 1)) : ∃ p, E p = X i :=
    chart_cancel_roots b F l hres (X i) (hinv i)
  choose v hv using hX
  let s : MvPolynomial (Fin (m+1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin m) ℂ)[X] :=
    MvPolynomial.aeval v
  have hes : E.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change E (s (X i)) = X i
    have h : s (X i) = v i := MvPolynomial.aeval_X _ _
    exact (congrArg E h).trans (hv i)
  let e := MvPolynomial.finSuccEquiv ℂ m
  let θ := E.comp e.toAlgHom
  have hs : Function.Surjective θ := by
    intro y
    refine ⟨e.symm (s y), ?_⟩
    change E (e (e.symm (s y))) = y
    rw [AlgEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hes y
  refine ⟨AlgEquiv.ofBijective θ ⟨Problem.pencil_hopfian θ.toRingHom hs, hs⟩, 0, ?_⟩
  change E ((MvPolynomial.finSuccEquiv ℂ m) (X 0)) = F
  rw [MvPolynomial.finSuccEquiv_X_zero]
  simp [E, Polynomial.eval₂AlgHom_apply]
```

```lean
open scoped Polynomial

theorem chart_graph_division
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (π f : A) (u y : R)
    (hn : b π ≠ 0) (hu : u - b f = b π * y)
    (hres : ∀ s : A, b π ∣ b s → π ∣ s) (r : R) :
    (∃ p : A[X], Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _) p = b π * r) ↔
    ∃ (s : A) (q : A[X]),
      r = b s + y * Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _) q := by
  let E := Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)
  let L : A[X] := Polynomial.X - Polynomial.C f
  have hC (s : A) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hL : E L = b π * y := by
    simpa [E, L, Polynomial.eval₂AlgHom_apply] using hu
  change (∃ p : A[X], E p = b π * r) ↔ ∃ (s : A) (q : A[X]), r = b s + y * E q
  constructor
  · rintro ⟨p, hp⟩
    have hd : L ∣ p - Polynomial.C (p.eval f) := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (p - Polynomial.C (p.eval f)).eval f = 0
      simp
    obtain ⟨q, hq⟩ := hd
    have he := congrArg E hq
    rw [map_sub, hC, map_mul, hL, hp] at he
    have hb : b (p.eval f) = b π * (r - y * E q) := by
      linear_combination -he
    obtain ⟨s, hs⟩ := hres _ ⟨_, hb⟩
    rw [hs, map_mul b] at he
    refine ⟨s, q, mul_left_cancel₀ hn ?_⟩
    linear_combination he
  · rintro ⟨s, q, hr⟩
    refine ⟨Polynomial.C (π * s) + L * q, ?_⟩
    rw [map_add, hC, map_mul b, map_mul E, hL, hr]
    ring
```
