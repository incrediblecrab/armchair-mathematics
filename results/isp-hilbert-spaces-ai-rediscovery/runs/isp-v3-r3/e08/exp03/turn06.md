REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The polynomial transfer implication compiled in Lean. The obstruction is finding a Banach counterexample \(S\) and a nonzero \(p(S)\) satisfying the Gram bounds. On \(c_0\) this is impossible for **every** such polynomial, not just for the two choices tested: the lower and upper Gram bounds alone would force \(p(S)\) to be compact.

**Why the transfer works.** Write \(A=p(S)\ne0\), and suppose a positive form \(G\) satisfies the three proposed inequalities. Since \(\ker A\) is closed and \(S\)-invariant and is not the whole space, it is zero. Thus \(G(x,x)^{1/2}\) is a norm. Let \(J_0:X\to H_0\) be the inclusion into its Hilbert completion. The upper bound makes \(J_0\) continuous for the original Banach norm; the stability bound extends \(S\) to \(T_0\) on \(H_0\); and the lower bound extends \(J_0x\mapsto Ax\) to a bounded map \(B_0:H_0\to X\). The identity \(B_0T_0=SB_0\) holds on \(J_0X\) by commutation of \(A\) and \(S\), hence everywhere by density.

Quotient \(H_0\) by the closed \(T_0\)-invariant subspace \(\ker B_0\). On the quotient \(H\), the induced maps satisfy \(TJ=JS\), \(BJ=A\), and \(B\) is injective. The map \(J\) has dense range and is injective because \(BJ=A\) is injective. Consequently \(H\) is separable and infinite-dimensional if \(X\) is. On the dense range of \(J\),
\[
JB(Jx)=JAx=Jp(S)x=p(T)Jx,
\]
so \(JB=p(T)\) everywhere. For \(h\ne0\), put \(M=\operatorname{orbitClosure}(T,h)\). Then \(J^{-1}M\) is closed and \(S\)-invariant, and contains \(Bh\ne0\) because \(JBh=p(T)h\in M\). Hence \(J^{-1}M=X\). Closedness of \(M\) and density of \(JX\) now give \(M=H\). This last implication is the Lean result from turn 1; in particular, it applies to **all** nonzero completion vectors.

**Why the \(c_0\) search fails.** Let \(A:c_0\to X\) be any bounded linear map and suppose
\[
\|Ax\|^2\le q(x)\le C^2\|x\|_\infty^2,\qquad q(x)=G(x,x).
\]
Choose disjointly supported unit-ball vectors \(u_1,\ldots,u_n\), with \(n\) a power of two. For a Hadamard matrix \(D\) of order \(n\), each \(w_j=\sum_i D_{ji}u_i\) is still in the unit ball. Expanding the form and using \(D^\mathsf{T}D=nI\) gives
\[
\sum_i\|Au_i\|^2\ \le\ \sum_i q(u_i)
=\frac1n\sum_j q(w_j)\ \le\ C^2.
\]
If \(A\) were noncompact, its distance \(d\) to the norm-closed space of compact operators would be positive. For every coordinate cutoff \(P_m\), \(AP_m\) has finite rank, so \(\|A(I-P_m)\|\ge d\). Since \(I-P_m\) maps the unit ball onto the tail unit ball, density of finitely supported Gaussian-rational vectors there gives a tail unit-ball vector \(u\) with \(\|Au\|>d/2\). Taking the next cutoff beyond its support produces arbitrarily many disjoint such vectors. The displayed inequality fails as soon as \(n(d/2)^2>C^2\). Thus \(A\) must be compact. Applied to \(A=p(S)\ne0\), this contradicts Lomonosov’s theorem, since \(A\) commutes with \(S\).

Two exact rational certificates were checked in turn 5. In both, summing the lower constraints on the \(u_i\) with weight \(1\) and the upper constraints on the \(w_j\) with weight \(1/n\) cancels the entire Gram matrix. The stability constraints include \(Su_i\) and \(Sw_j\) but have multiplier zero: no choice of \(L\) repairs the contradiction.

| Operator and polynomial | Test vectors | \(C,L\) | Certified contradiction |
|---|---|---|---|
| \(\|S\|\le1/4,\ p(z)=1+z\) | Four coordinate vectors; \(\|(I+S)e_i\|\ge3/4\) | \(5/4,1\) | \(0\ge4(3/4)^2-(5/4)^2=11/16\) |
| \(\|S\|_{\rm ess}=1,\ p(z)=z\) | Eight disjoint tail blocks with \(\|Su_i\|>3/4\) | \(2,2\) | \(0\ge8(3/4)^2-2^2=1/2\) |

The second certificate covers a **noninvertible** polynomial operator: take \(\lambda\in\sigma(R)\) for an all-nonzero-cyclic \(R\) on \(c_0\), and set \(S=(R-\lambda I)/\|R-\lambda I\|_{\rm ess}\). The denominator is positive: \(R\) cannot be scalar, and a nonzero compact \(R-\lambda I\) would contradict Lomonosov’s theorem. The tail argument supplies the blocks existentially; the computation checked the rational certificate, not the coordinates of a particular Read operator.

**What remains open on this line.** The finite-to-global step also compiled: take the entry bound \(R(x,y)=C^2\|x\|\|y\|\) and the lower bound \(\|p(S)x\|^2\). The permitted Gram entries lie in a product of compact complex disks. Each Hermitian, sesquilinear, lower-bound, and stability test is closed there, so feasibility of **every** finite subsystem with the **same** \(p,C,L\) yields a global form. On a dense \(S\)-stable Gaussian-rational core, the entry bound extends the form continuously, and density of the scalars gives complex sesquilinearity. I did not establish that finite-feasibility hypothesis for any Banach counterexample outside the excluded class. The transfer is therefore a conditional route to `answer_notP`, not evidence for either answer.

**Compiled Lean text.** The following declarations are from the successful submissions in turns 1, 2, and 4, respectively; no separate axiom audit was run.

```lean
theorem all_nonzero_cyclic_of_polynomial_transfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : X →L[ℂ] X) (T : H →L[ℂ] H)
    (J : X →L[ℂ] H) (B : H →L[ℂ] X) (p : Polynomial ℂ)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hJ : DenseRange J) (hB : Function.Injective B)
    (hinter : ∀ x : X, J (S x) = T (J x))
    (hpoly : ∀ h : H, J (B h) =
      ∑ n ∈ p.support, p.coeff n • ((T : H → H)^[n]) h) :
    ∀ h : H, h ≠ 0 → orbitClosure T h = ⊤ := by
  intro h hh
  let M := orbitClosure T h
  let N := M.comap J.toLinearMap
  have hc : IsClosed (M : Set H) := orbitClosure_closed T h
  have hcN : IsClosed (N : Set X) := hc.preimage J.continuous
  have hiN : ∀ x ∈ N, S x ∈ N := by
    intro x hx
    change J (S x) ∈ M
    rw [hinter]
    exact orbitClosure_invariant T h hx
  have hBh : B h ∈ N := by
    change J (B h) ∈ M
    rw [hpoly]
    exact M.sum_mem fun n _ => M.smul_mem _ (iterate_mem_orbitClosure T h n)
  rcases hS N hcN hiN with hbot | htop
  · rw [hbot] at hBh
    have hz : B h = 0 := by simpa using hBh
    exact (hh (hB (hz.trans (map_zero B).symm))).elim
  · have hr : Set.range J ⊆ (M : Set H) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ N := by rw [htop]; trivial
      exact hx
    exact le_antisymm le_top (fun y _ => closure_minimal hr hc (hJ y))

theorem gram_signed_sum_witness
    {X : Type} [AddCommGroup X] (q : X → ℝ)
    (hpar : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (x : ℕ → X) (n : ℕ) :
    ∃ s : ℕ → Bool, q 0 + ∑ i ∈ Finset.range n, q (x i) ≤
      q (∑ i ∈ Finset.range n, if s i = true then x i else -x i) := by
  classical
  induction n with
  | zero => exact ⟨fun _ => true, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    let a := ∑ i ∈ Finset.range n, if s i = true then x i else -x i
    change q 0 + ∑ i ∈ Finset.range n, q (x i) ≤ q a at hs
    let t (b : Bool) (i : ℕ) := if i = n then b else s i
    have extend (b : Bool) :
        (∑ i ∈ Finset.range (n + 1), if t b i = true then x i else -x i) =
          a + (if b = true then x n else -x n) := by
      have hpre :
          (∑ i ∈ Finset.range n, if t b i = true then x i else -x i) = a := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [t, (Finset.mem_range.mp hi).ne]
      rw [Finset.sum_range_succ, hpre]
      simp [t]
    by_cases h : q a + q (x n) ≤ q (a + x n)
    · refine ⟨t true, ?_⟩
      rw [extend, Finset.sum_range_succ]
      simp only [if_true]
      linarith
    · refine ⟨t false, ?_⟩
      rw [extend, Finset.sum_range_succ]
      simp only [Bool.false_eq_true, if_false, ← sub_eq_add_neg]
      linarith [hpar a (x n)]

theorem gram_finite_cube_obstruction
    {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (A : X → Y) (q : X → ℝ) (hzero : q 0 = 0)
    (hpar : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (x : ℕ → X) (n : ℕ) (C : ℝ)
    (hlower : ∀ i < n, ‖A (x i)‖ ^ 2 ≤ q (x i))
    (hupper : ∀ s : ℕ → Bool,
      q (∑ i ∈ Finset.range n, if s i = true then x i else -x i) ≤ C ^ 2) :
    ∑ i ∈ Finset.range n, ‖A (x i)‖ ^ 2 ≤ C ^ 2 := by
  obtain ⟨s, hs⟩ := gram_signed_sum_witness q hpar x n
  rw [hzero, zero_add] at hs
  exact (Finset.sum_le_sum fun i hi => hlower i (Finset.mem_range.mp hi)).trans
    (hs.trans (hupper s))

def transferGramTest {K X : Type} [Add X] [SMul K X]
    (e : K → ℂ) (S : X → X) (lower : X → ℝ) (L : ℝ)
    (G : X × X → ℂ) (a : K) (x y z : X) : Prop :=
  G (x, y) = star (G (y, x)) ∧
  G (x, a • y + z) = e a * G (x, y) + G (x, z) ∧
  lower x ≤ (G (x, x)).re ∧
  (G (S x, S x)).re ≤ L ^ 2 * (G (x, x)).re

theorem transferGram_finite_to_global
    {K X : Type} [Add X] [SMul K X]
    (e : K → ℂ) (S : X → X) (lower : X → ℝ) (L : ℝ)
    (R : X × X → ℝ)
    (hfin : ∀ d : Finset (K × X × X × X), ∃ G : X × X → ℂ,
      (∀ i, ‖G i‖ ≤ R i) ∧ ∀ t ∈ d,
        transferGramTest e S lower L G t.1 t.2.1 t.2.2.1 t.2.2.2) :
    ∃ G : X × X → ℂ, (∀ i, ‖G i‖ ≤ R i) ∧
      ∀ a x y z, transferGramTest e S lower L G a x y z := by
  classical
  let D (i : X × X) := Metric.closedBall (0 : ℂ) (R i)
  letI (i : X × X) : CompactSpace ↥(D i) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let V := (i : X × X) → ↥(D i)
  let get (g : V) (i : X × X) : ℂ := (g i).val
  have bound (g : V) (i : X × X) : ‖get g i‖ ≤ R i := by
    have h : dist (get g i) (0 : ℂ) ≤ R i := (g i).property
    simpa only [dist_zero_right] using h
  have ev (i : X × X) : Continuous (fun g : V => get g i) :=
    continuous_subtype_val.comp (continuous_apply i)
  let F (t : K × X × X × X) : Set V :=
    {g | transferGramTest e S lower L (get g) t.1 t.2.1 t.2.2.1 t.2.2.2}
  have closedF (t : K × X × X × X) : IsClosed (F t) := by
    rcases t with ⟨a, x, y, z⟩
    change IsClosed
      ({g : V | get g (x, y) = star (get g (y, x))} ∩
       ({g : V | get g (x, a • y + z) = e a * get g (x, y) + get g (x, z)} ∩
        ({g : V | lower x ≤ (get g (x, x)).re} ∩
         {g : V | (get g (S x, S x)).re ≤ L ^ 2 * (get g (x, x)).re})))
    exact (isClosed_eq (ev _) (ev _).star).inter
      ((isClosed_eq (ev _) ((continuous_const.mul (ev _)).add (ev _))).inter
        ((isClosed_le continuous_const (Complex.continuous_re.comp (ev _))).inter
          (isClosed_le (Complex.continuous_re.comp (ev _))
            (continuous_const.mul (Complex.continuous_re.comp (ev _))))))
  by_contra hn
  have cover : Set.univ ⊆ ⋃ t, (F t)ᶜ := by
    intro g _
    by_contra h
    apply hn
    refine ⟨get g, bound g, fun a x y z => ?_⟩
    by_contra htest
    exact h (Set.mem_iUnion.mpr ⟨(a, x, y, z), htest⟩)
  obtain ⟨d, hd⟩ := (isCompact_univ : IsCompact (Set.univ : Set V)).elim_finite_subcover
    (fun t => (F t)ᶜ) (fun t => (closedF t).isOpen_compl) cover
  obtain ⟨G, hG, htests⟩ := hfin d
  let g : V := fun i => ⟨G i, by
    change dist (G i) (0 : ℂ) ≤ R i
    simpa only [dist_zero_right] using hG i⟩
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hd (Set.mem_univ g))
  obtain ⟨htd, hfail⟩ := Set.mem_iUnion.mp ht
  exact hfail (htests t htd)
```
