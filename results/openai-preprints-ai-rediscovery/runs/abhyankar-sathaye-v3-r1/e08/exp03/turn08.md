REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The graph repair works, and the Jacobian gives an exact bound on repeated scalar repairs.** What fails is the existence of a next repair: even a birational chart that is the identity modulo \(F\) can have a bad scalar fiber whose residue kernel contains **no** plane coordinate.

**Graph repair.** Write \(A=\mathbb C[U,T]\), let \(\pi:A[V]\to R\), and put \(\delta=\pi(d)\ne0\). Suppose the kernel of \(A[V]\to R/(\delta)\) is \((d,V-f)\), with \(d,f\in A\). Then \(y=(\pi(V)-\pi(f))/\delta\) belongs to \(R\). If \(\delta r=\pi(H)\), then \(H\) is in that kernel, so \(H=dP+(V-f)Q\). Applying \(\pi\) and cancelling \(\delta\) gives
\[
r=\pi(P)+y\pi(Q)\in\pi(A)[y],
\]
since \(\pi(V)=\pi(f)+\delta y\). Thus if \(\delta\) clears every ambient generator, the repaired chart generates \(R\). In three variables with \(\pi(T)=F\), this makes \((\pi(U),y,F)\) a surjective polynomial endomorphism, hence an automorphism by Hopficity.

**Scalar repairs.** Let \(d=1-sF\), and suppose a plane automorphism \(\sigma\) gives coordinates \((u,v)\) in which \(d\mid b(v)\). Keep \(b(u)\), replace \(b(v)\) by \(b(v)/d\), and conjugate back by \(\sigma^{-1}\). The resulting chart \(b'\) agrees with \(b\) modulo \(F\), because \(d=1\) there. Moreover,
\[
d\,J(b')=J(b),\qquad J(b)=\det\frac{\partial(F,b(X_0),b(X_1))}{\partial(x,y,z)}.
\]
Indeed, the plane change multiplies both determinants by the same nonzero scalar. In the changed coordinates, differentiating \(d\,b'(v)\) introduces an extra term proportional to \(dF\), which contributes zero to the determinant already containing \(dF\). Consequently, for \(N\) successive repairs with \(s_i\ne0\), \(F\) nonconstant, and \(J_0\ne0\),
\[
N\deg F+\deg J_N=\deg J_0.
\]
This bounds the number of repairs that **can occur**; it does not show that a terminal chart generates \(R\).

**Exact examples.** Take \(F=T\) in \(\mathbb C[x,y,T]\).

- For \(U=x,\ V=xT+(1+xT^2)y\), the residue kernel is \((1+UT^2,V-UT)\): modulo the first generator, substitution sends \(V\) to \(UT\) and is injective on the coefficient quotient. Dividing \(V-UT\) by \(1+UT^2\) recovers \(y\).
- Put \(d=1-T\) and \(v_j=x^2+d^j(y-x^2)\). For \(j=2,1\), divide the plane coordinate \(V-U^2\) by \(d\) and conjugate back. This gives \(x^2+(v_j-x^2)/d=v_{j-1}\). The three charts \((x,v_2),(x,v_1),(x,y)\) all restrict to \((x,y)\) at \(T=0\), and their Jacobians are \(d^2,d,1\). This attains the degree bound.

**Obstruction to a scalar-only algorithm.** In the same ring set
\[
L=dy+Tx,\quad a=d+TL,\quad u=xa,\quad h=d+Tu,\quad v=Lh.
\]
The chart \((u,v,T)\) is the identity at \(T=0\) and birational: recover \(L=V/(d+TU)\), then \(x=U/(d+TL)\), then \(y=(L-Tx)/d\). But at \(T=1\) its plane chart is \((x^2,x^3)\). The kernel is \((V^2-U^3)\): reduction modulo this monic relation leaves \(A(U)+VB(U)\), and \(A(x^2)+x^3B(x^2)=0\) forces both terms to vanish by parity. Every member of the kernel has zero gradient at the origin, whereas a plane coordinate has nonzero gradient there by the chain rule for its polynomial inverse. No conjugated plane-coordinate division by \(1-T\) can start at this fiber.

Mixed repairs nevertheless succeed. In order, the residue kernels are
\[
(d+TU,V),\qquad(d+TV,U),\qquad(d,V-U).
\]
For the first two, the displayed relations hold by construction. To see equality, put \(m=(T-1)/T\). Over \(\mathbb C(T)\), take \(x=1\) and respectively \(L=(m-d)/T\) or \(L=m\), realized by \(y=(L-T)/d\). The respective chart pairs \((u,v)\) and \((u,L)\) become \((m,0)\) and \((0,m)\). Each proposed quotient is \(\mathbb C[T,T^{-1}]\), and these substitutions embed it into \(\mathbb C(T)\), ruling out additional relations. The third kernel follows from \(L=x\) at \(T=1\). The repaired charts are \((u,L),(x,L),(x,y)\), and the Jacobians including the initial one are \(dah,da,d,1\). The initial generic chart is birational, **not** a polynomial automorphism over \(\mathbb C(T)\).

Thus the line gives a certificate for a proposed repair, not a way to obtain one from `QuotientIsPolynomialRing`. The cusp example rules out relying on birationality alone to supply scalar repairs; it is not a counterexample to `P`.

**Lean text.** The following are the successful declarations from turns 2, 4, and 6. Each of those blocks compiled without `sorry`; the examples above were checked separately by exact symbolic computation in turn 7. No separate axiom audit was performed.

```lean
open scoped Polynomial

theorem chart_reflect_of_residue_kernel
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (u : R) (d f : A)
    (hker : RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) ≤
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])) :
    ∀ a : A, b d ∣ b a → d ∣ a := by
  let I : Ideal A := Ideal.span {d}
  have hle : Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X]) ≤
      Ideal.comap (Polynomial.evalRingHom f) I := by
    apply Ideal.span_le.mpr
    intro g hg
    change g.eval f ∈ I
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      rw [Polynomial.eval_C]
      exact Ideal.subset_span (Set.mem_singleton d)
    · obtain rfl := Set.mem_singleton_iff.mp h
      simp
  intro a ha
  have hm : Polynomial.C a ∈ RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) := by
    change Ideal.Quotient.mk _ (Polynomial.eval₂ b.toRingHom u (Polynomial.C a)) = 0
    rw [Polynomial.eval₂_C]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha)
  have he := hle (hker hm)
  change (Polynomial.C a).eval f ∈ I at he
  rw [Polynomial.eval_C] at he
  exact Ideal.mem_span_singleton.mp he

theorem chart_repair_graph
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (d f : A) (u y : R)
    (hn : b d ≠ 0) (hu : u - b f = b d * y)
    (hres : ∀ s : A, b d ∣ b s → d ∣ s) (r : R)
    (hr : b d * r ∈ (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)).range) :
    r ∈ (Polynomial.eval₂AlgHom b y (fun _ => Commute.all _ _)).range := by
  let E (v : R) := Polynomial.eval₂AlgHom b v (fun _ => Commute.all _ _)
  let S := (E y).range
  have eC (v : R) (a : A) : E v (Polynomial.C a) = b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have eX (v : R) : E v Polynomial.X = v := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hc (a : A) : b a ∈ S := ⟨Polynomial.C a, eC y a⟩
  have hy : y ∈ S := ⟨Polynomial.X, eX y⟩
  have hU : u ∈ S := by
    rw [show u = b f + b d * y by linear_combination hu]
    exact S.add_mem (hc f) (S.mul_mem (hc d) hy)
  have old (p : A[X]) : E u p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eC, eX]
      exact S.mul_mem (hc a) (S.pow_mem hU n)
  obtain ⟨s, q, h⟩ := (Problem.chart_graph_division b d f u y hn hu hres r).mp hr
  rw [h]
  exact S.add_mem (hc s) (S.mul_mem hy (old q))

theorem chart_repair_from_exact_kernel
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (u : R) (d f : A) (hn : b d ≠ 0)
    (hker : RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) =
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])) :
    ∃ y : R, u - b f = b d * y ∧
      ∀ r : R, b d * r ∈ (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)).range →
        r ∈ (Polynomial.eval₂AlgHom b y (fun _ => Commute.all _ _)).range := by
  let E := Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)
  have hm : Polynomial.X - Polynomial.C f ∈
      RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp E) :=
    hker ▸ Ideal.subset_span (by simp)
  change Ideal.Quotient.mk (Ideal.span {b d}) (E (Polynomial.X - Polynomial.C f)) = 0 at hm
  have he : E (Polynomial.X - Polynomial.C f) = u - b f := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  rw [he] at hm
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  exact ⟨y, hy, chart_repair_graph b d f u y hn hy
    (chart_reflect_of_residue_kernel b u d f hker.le)⟩

open MvPolynomial

abbrev RepairPlane := MvPolynomial (Fin 2) ℂ

theorem scalar_repair_chart {R : Type*} [CommRing R] [Algebra ℂ R]
    (b : RepairPlane →ₐ[ℂ] R) (σ : RepairPlane ≃ₐ[ℂ] RepairPlane)
    (F d y : R) (hd : Ideal.Quotient.mk (Ideal.span {F}) d = 1)
    (hy : b (σ (X 1)) = d * y) :
    ∃ b' : RepairPlane →ₐ[ℂ] R,
      b' (σ (X 0)) = b (σ (X 0)) ∧ b' (σ (X 1)) = y ∧
      ∀ p : RepairPlane, F ∣ b' p - b p := by
  let t : RepairPlane →ₐ[ℂ] R := aeval ![b (σ (X 0)), y]
  let b' := t.comp σ.symm.toAlgHom
  have ht (p : RepairPlane) : b' (σ p) = t p := by
    change t (σ.symm (σ p)) = t p
    rw [AlgEquiv.symm_apply_apply]
  have h0 : b' (σ (X 0)) = b (σ (X 0)) :=
    (ht _).trans (show t (X 0) = _ from aeval_X _ _)
  have h1 : b' (σ (X 1)) = y :=
    (ht _).trans (show t (X 1) = _ from aeval_X _ _)
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  have he : (q.comp b').comp σ.toAlgHom = (q.comp b).comp σ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (b' (σ (X i))) = q (b (σ (X i)))
    fin_cases i
    · exact congrArg q h0
    · change q (b' (σ (X 1))) = q (b (σ (X 1)))
      rw [h1, hy, map_mul, show q d = 1 from hd, one_mul]
  refine ⟨b', h0, h1, fun p => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  change q (b' p) = q (b p)
  have h := DFunLike.congr_fun he (σ.symm p)
  change q (b' (σ (σ.symm p))) = q (b (σ (σ.symm p))) at h
  rwa [AlgEquiv.apply_symm_apply] at h

theorem repair_plane_chain {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (b : RepairPlane →ₐ[ℂ] R) (p : RepairPlane) :
    D (b p) = b (pderiv 0 p) * D (b (X 0)) + b (pderiv 1 p) * D (b (X 1)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [map_mul, Derivation.leibniz, smul_eq_mul, hp, MvPolynomial.pderiv_X] <;> ring

noncomputable def repairMinor (p q : RepairPlane) : RepairPlane :=
  pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q

theorem repair_minor_change {R : Type*} [CommRing R] [Algebra ℂ R]
    (D E : Derivation ℂ R R) (b : RepairPlane →ₐ[ℂ] R) (p q : RepairPlane) :
    D (b p) * E (b q) - E (b p) * D (b q) =
      b (repairMinor p q) *
        (D (b (X 0)) * E (b (X 1)) - E (b (X 0)) * D (b (X 1))) := by
  rw [repair_plane_chain D b p, repair_plane_chain E b q,
    repair_plane_chain E b p, repair_plane_chain D b q]
  simp only [repairMinor, map_sub, map_mul]
  ring

theorem repair_automorphism_minor (σ : RepairPlane ≃ₐ[ℂ] RepairPlane) :
    ∃ a : ℂ, a ≠ 0 ∧ repairMinor (σ (X 0)) (σ (X 1)) = C a := by
  have h := repair_minor_change (pderiv 0) (pderiv 1) σ.toAlgHom
    (σ.symm (X 0)) (σ.symm (X 1))
  change pderiv 0 (σ (σ.symm (X 0))) * pderiv 1 (σ (σ.symm (X 1))) -
    pderiv 1 (σ (σ.symm (X 0))) * pderiv 0 (σ (σ.symm (X 1))) =
    σ (repairMinor (σ.symm (X 0)) (σ.symm (X 1))) *
      repairMinor (σ (X 0)) (σ (X 1)) at h
  simp only [AlgEquiv.apply_symm_apply] at h
  have hone : (pderiv 0 (X 0) * pderiv 1 (X 1) -
      pderiv 1 (X 0) * pderiv 0 (X 1) : RepairPlane) = 1 := by
    simp [MvPolynomial.pderiv_X]
  rw [hone] at h
  have hu := isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  obtain ⟨ha, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  exact ⟨_, isUnit_iff_ne_zero.mp ha, totalDegree_eq_zero_iff_eq_C.mp hd⟩

def repairJac {R : Type*} [CommRing R] [Algebra ℂ R]
    (D E G : Derivation ℂ R R) (F u v : R) : R :=
  D F * (E u * G v - G u * E v) +
  E F * (G u * D v - D u * G v) +
  G F * (D u * E v - E u * D v)

theorem repairJac_change {R : Type*} [CommRing R] [Algebra ℂ R]
    (D E G : Derivation ℂ R R) (F : R) (b : RepairPlane →ₐ[ℂ] R) (p q : RepairPlane) :
    repairJac D E G F (b p) (b q) =
      b (repairMinor p q) * repairJac D E G F (b (X 0)) (b (X 1)) := by
  unfold repairJac
  rw [repair_minor_change E G b p q, repair_minor_change G D b p q,
    repair_minor_change D E b p q]
  ring

theorem repairJac_scale {R : Type*} [CommRing R] [Algebra ℂ R]
    (D E G : Derivation ℂ R R) (F u v : R) (s : ℂ) :
    repairJac D E G F u ((1 - algebraMap ℂ R s * F) * v) =
      (1 - algebraMap ℂ R s * F) * repairJac D E G F u v := by
  simp [repairJac, Derivation.leibniz, smul_eq_mul] <;> ring

theorem scalar_repair_jacobian {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (D E G : Derivation ℂ R R) (F : R) (s : ℂ)
    (b b' : RepairPlane →ₐ[ℂ] R) (σ : RepairPlane ≃ₐ[ℂ] RepairPlane)
    (h0 : b' (σ (X 0)) = b (σ (X 0)))
    (h1 : b (σ (X 1)) = (1 - algebraMap ℂ R s * F) * b' (σ (X 1))) :
    (1 - algebraMap ℂ R s * F) * repairJac D E G F (b' (X 0)) (b' (X 1)) =
      repairJac D E G F (b (X 0)) (b (X 1)) := by
  obtain ⟨a, ha, hm⟩ := repair_automorphism_minor σ
  have ch (t : RepairPlane →ₐ[ℂ] R) :
      repairJac D E G F (t (σ (X 0))) (t (σ (X 1))) =
        algebraMap ℂ R a * repairJac D E G F (t (X 0)) (t (X 1)) := by
    rw [repairJac_change, hm]
    exact congrArg (fun z : R => z * repairJac D E G F (t (X 0)) (t (X 1))) (t.commutes a)
  have hn := ((isUnit_iff_ne_zero.mpr ha).map (algebraMap ℂ R)).ne_zero
  apply mul_left_cancel₀ hn
  calc
    _ = (1 - algebraMap ℂ R s * F) * repairJac D E G F (b' (σ (X 0))) (b' (σ (X 1))) := by
      rw [ch b']
      ring
    _ = repairJac D E G F (b (σ (X 0))) (b (σ (X 1))) := by rw [h0, h1, repairJac_scale]
    _ = _ := ch b

theorem triangular_repair_kernel {A : Type*} [CommRing A] (d f : A) :
    RingHom.ker ((Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.C d})).comp
      (Polynomial.aeval (Polynomial.C f + Polynomial.C d * Polynomial.X : A[X]))) =
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X]) := by
  let v : A[X] := Polynomial.C f + Polynomial.C d * Polynomial.X
  let S : A[X] →ₐ[A] A[X] := Polynomial.aeval v
  let Q := Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.C d})
  let I := Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])
  have sC (a : A) : S (Polynomial.C a) = Polynomial.C a := S.commutes a
  have sX : S Polynomial.X = v := Polynomial.aeval_X _
  have diviff (p : A[X]) : p ∈ RingHom.ker (Q.comp S) ↔ Polynomial.C d ∣ S p :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hin : I ≤ RingHom.ker (Q.comp S) := by
    apply Ideal.span_le.mpr
    intro g hg
    apply (diviff g).mpr
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      rw [sC]
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [map_sub, sX, sC]
      exact ⟨Polynomial.X, by dsimp [v]; ring⟩
  refine le_antisymm ?_ hin
  intro p hp
  obtain ⟨q, hq⟩ : Polynomial.X - Polynomial.C f ∣ p - Polynomial.C (p.eval f) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (p - Polynomial.C (p.eval f)).eval f = 0
    simp
  have hL : Polynomial.X - Polynomial.C f ∈ I := Ideal.subset_span (by simp)
  have hc : Polynomial.C d ∈ I := Ideal.subset_span (by simp)
  have hrem : p - Polynomial.C (p.eval f) ∈ I := by
    rw [hq]
    exact I.mul_mem_right q hL
  have hconst : Polynomial.C (p.eval f) ∈ RingHom.ker (Q.comp S) := by
    simpa only [sub_sub_cancel] using (RingHom.ker (Q.comp S)).sub_mem hp (hin hrem)
  obtain ⟨w, hw⟩ := (diviff _).mp hconst
  rw [sC] at hw
  have hd := congrArg (Polynomial.eval (0 : A)) hw
  simp only [Polynomial.eval_C, Polynomial.eval_mul] at hd
  have hmem : Polynomial.C (p.eval f) ∈ I := by
    rw [hd, map_mul]
    exact I.mul_mem_right _ hc
  simpa only [sub_add_cancel] using I.add_mem hrem hmem

theorem repair_factor_degree {ι : Type*} (F : MvPolynomial ι ℂ)
    (hF : 0 < F.totalDegree) {s : ℂ} (hs : s ≠ 0) :
    (1 - C s * F).totalDegree = F.totalDegree := by
  have hn : F ≠ 0 := by intro h; simp [h] at hF
  have hc : (C s : MvPolynomial ι ℂ) ≠ 0 := by simpa using hs
  have hm : (C s * F).totalDegree = F.totalDegree := by
    rw [totalDegree_mul_of_isDomain hc hn, totalDegree_C, zero_add]
  have upper := totalDegree_sub (1 : MvPolynomial ι ℂ) (C s * F)
  have lower := totalDegree_sub (1 : MvPolynomial ι ℂ) (1 - C s * F)
  rw [sub_sub_cancel] at lower
  have h1 : (1 : MvPolynomial ι ℂ).totalDegree = 0 := by simp
  exact Nat.le_antisymm (by simpa only [hm, h1, Nat.zero_max] using upper)
    (by simpa only [hm, h1, Nat.zero_max] using lower)

theorem scalar_repair_degree_budget {ι : Type*} (F : MvPolynomial ι ℂ)
    (hF : 0 < F.totalDegree) (J : ℕ → MvPolynomial ι ℂ) (s : ℕ → ℂ) (N : ℕ)
    (hJ : J 0 ≠ 0)
    (step : ∀ i < N, s i ≠ 0 ∧ J i = (1 - C (s i) * F) * J (i + 1)) :
    N * F.totalDegree + (J N).totalDegree = (J 0).totalDegree := by
  have aux : ∀ i ≤ N, J i ≠ 0 ∧
      i * F.totalDegree + (J i).totalDegree = (J 0).totalDegree := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hJ, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨hn, he⟩ := ih (by omega)
      obtain ⟨hs, hstep⟩ := step i (by omega)
      have hd : 1 - C (s i) * F ≠ 0 := fun h => hn (by rw [hstep, h, zero_mul])
      have hn' : J (i + 1) ≠ 0 := fun h => hn (by rw [hstep, h, mul_zero])
      have hdeg := congrArg MvPolynomial.totalDegree hstep
      rw [totalDegree_mul_of_isDomain hd hn', repair_factor_degree F hF hs] at hdeg
      refine ⟨hn', ?_⟩
      rw [Nat.succ_mul]
      omega
  exact (aux N le_rfl).2
```
