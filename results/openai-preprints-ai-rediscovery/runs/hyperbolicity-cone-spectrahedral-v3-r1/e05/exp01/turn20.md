REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The proposed second-order obstruction fails for the Vámos quartic:** a single normalized pencil of size 89 matches the curvature at every positive point of all five circuit-hyperplane faces, for every off-face tangent direction. It therefore also matches the residues obtained by approaching the lower-dimensional faces. A larger pencil, of size 1553, matches through **fourth order** on all five faces. Neither pencil is a representation of the cone.

**Schur limit, with arbitrary kernel multiplicity.** Suppose \(L\) represents the cone, \(L(\mathbf1)=I\), and its coefficient matrices \(A_i\) are PSD. For \(f\) positive on \(H\) and zero elsewhere,
\[
U=\ker L(f)=\bigcap_{i\in H}\ker A_i,
\]
because the nonnegative terms in \(\sum_{i\in H} f_i u^\top A_i u\) must vanish separately. Write \(B=L(f)|_{U^\perp}\succ0\). For an off-face tangent \(y\), smoothness gives feasible points \(f+s y+O(s^2)\mathbf1\) for both signs of \(s\). Testing on each \(u\in U\) gives \(u^\top L(y)u=0\); polarization gives \(L(y)|_{U\times U}=0\).

Thus the pencil at \(f+s y+s^2t\mathbf1\), in the order \(U^\perp,U\), is
\[
\begin{pmatrix} B+sC+s^2tI&sV\\sV^\top&s^2tI\end{pmatrix}.
\]
For each fixed \(t\), the upper block is positive definite near \(s=0\). For \(s\ne0\) its Schur test is \(tI\succeq V^\top(B+sC+s^2tI)^{-1}V\). Every \(t\) strictly above the limiting largest eigenvalue eventually passes, and every \(t\) strictly below it eventually fails. Consequently
\[
R(f,y)=\lambda_{\max}(V^\top B^{-1}V).
\]
The compiled lemma `faceSchur_threshold_limit` below proves the threshold limit on a compact space of direction pairs. In this application \(b(a,u)=a^\top Ba\), \(c(a,u)=a^\top Ca\), and \(v(a,u)=a^\top Vu\) on the two unit spheres. Maximizing \(v^2/b\) first over \(a\) gives \(u^\top V^\top B^{-1}Vu\); maximizing over \(u\) gives the displayed eigenvalue. No step requires \(\dim U=1\).

**Exact face calculation.** Number the pairs \(P_i=(2i,2i+1)\), \(0\le i<4\). The quartic is the sum of the squarefree degree-four monomials except the five \(P_i\cup P_j\) with \((i,j)\ne(2,3)\). There are two face orbits, represented by \(H=P_0\cup P_1\) and \(H=P_0\cup P_2\). Order the four supported and four complementary coordinates by their original indices. For the complementary tangent \(z\), put
\[
S=z_0+z_1=-z_2-z_3,\qquad u=z_0-z_1,\qquad v=z_2-z_3,\qquad
k=(2S^2+u^2+v^2)/4.
\]
Every off-face gradient coordinate is \(e_3(f)\), and every supported one is zero. Indeed, any three supported coordinates and one complementary coordinate form a basis, while \(H\) does not. Thus \(D_{\mathbf1}p(f)=4e_3(f)>0\). Setting \(N=-[s^2]p(f+sz)\), direct expansion gives
\[
N=f_0f_1S^2+f_2f_3 m+(f_0+f_1)(f_2+f_3)k,\qquad
m=\begin{cases}
 S^2 & H=P_0\cup P_1,\\
 (3S^2+v^2)/4 & H=P_0\cup P_2 .
\end{cases}
\]
For a supported cross-pair, every complementary pair is allowed, giving coefficient \(-e_2(z)=k\). For a whole supported pair, deleting both forbidden complementary pairs gives \(S^2\); when the second complementary pair is allowed, this becomes \(S^2-z_2z_3=(3S^2+v^2)/4\). This accounts for every term. The requested threshold is \(R=N/(4e_3(f))\).

In particular, keep \(f_i,f_j>0\) fixed and put the other two coordinates equal to \(\epsilon h_k,\epsilon h_l\) with \(h_k,h_l>0\). If \(D_{ij}\) denotes the coefficient of \(f_if_j\) in \(N\), then
\[
\lim_{\epsilon\downarrow0}\epsilon R=\frac{D_{ij}}{4(h_k+h_l)}.
\]
These residues are compatible, not just individually nonnegative. To see this, set
\[
d_0=(1,0,1),\quad d_1=(-1,0,1),\quad d_2=(0,1,-1),\quad d_3=(0,1,1),
\qquad B(f)=\sum_i f_i d_i d_i^\top,\quad J=B(f)^{-1}.
\]
For the first face take
\[
W=\begin{pmatrix} S&0&0&0\\0&S&0&0\\0&0&u&v\end{pmatrix},\qquad G=I_4.
\]
For the second take
\[
W=\begin{pmatrix}S&v&0&0&0&0\\0&0&S&0&0&0\\0&0&0&u&S&v\end{pmatrix},
\qquad G=\operatorname{diag}(3,1,4,4,1,3)/4 .
\]
Then, identically in \(f,z\),
\[
\det B(f)=4e_3(f),\qquad \operatorname{tr}(W^\top JWG)=N/e_3(f)=4R.
\]
For example, the coefficient of \(f_if_j\) in the adjugate numerator is \(\|(d_i\times d_j)^\top W\|_G^2=4D_{ij}\). This verifies all six pair residues with the *same* inverse pencil.

Use \(Y=\sum_{i\notin H}x_i\) as transverse coordinate, so \(x_H=f\) and \(x_{H^c}=s z+(Y/4)\mathbf1\). In this chart the quadratic threshold coefficient is \(4R\). A scalar kernel coordinate with diagonal entry \(Y\), supported range block \(B(f)\otimes G\), and cross block \(s\,\mathrm{vec}(WG)\) realizes exactly that coefficient (row-major vectorization). A sufficiently large common \(YI\) on the range makes every off-face coefficient positive definite without changing the quadratic coefficient. In the direct sum over the five faces, only the matching block is singular at a positive point of each face: every other block has a positive definite off-face coefficient with positive weight there. The sizes are \(13+4\cdot19=89\). The sum at \(\mathbf1\) is positive definite, so congruence normalizes this single pencil without changing any threshold.

**How far the obstruction survived higher-order tests.** Write the threshold in the same chart as \(Y=s^2r+s^3h+s^4k+O(s^5)\). If the range block is \(D+sC+YC_0\), the cross block is \(s w\), and \(q=D^{-1}w\), expanding the scalar Schur equation gives
\[
r=w^\top q,\qquad h=-q^\top Cq,\qquad
k_L=(Cq)^\top D^{-1}(Cq)-r q^\top C_0q.
\]
Exact rational calculations matched the cubic coefficient in both face orbits. A genuine failure appeared at order four: in the unpadded 13-dimensional wedge family on \(P_0\cup P_1\), at \(f=(1,1,1,1)\) and \(z=(1,1,-1,-1)\), \(k_L-k_p=1/4\) independently of the four Hodge-star parameters. Even allowing an arbitrary common mean change, the necessary fourth-contact equations on the complex null conic of \(r\) had Gröbner basis \([1]\) for that family.

The failure does **not** extend to arbitrary size. An additional range block with supported matrix \(B(f)\), coupled to the visible range by \(sE(z)\) and not directly to the kernel, adds \(\|E(z)q\|_J^2\) to \(k_L\) without changing \(r,h\). This explains why excluding the visible wedge family was insufficient. The exact repairs were:

| Face representative | Visible size | Additional three-dimensional range copies | Fourth-contact size |
|---|---:|---:|---:|
| \(P_0\cup P_1\) | 13 | \(4+48\) | 169 |
| \(P_0\cup P_2\) | 19 | \(1+108\) | 346 |

More precisely, for the first orbit put \(c=J_{22}\) and \(X=J_{00}J_{11}-J_{01}^2\), with indices starting at zero. The uncorrected wedge gap was
\[
4(k_p-k_L)=-\det(J)S^4+cX S^2(u^2+v^2)+(4cX-\det J)u^2v^2.
\]
Turn 15 verified its decomposition into four positive inverse-pencil squares and a signed Gram form on 48 features \(F_{\ell ik}=W_{\cdot\ell}(JW)_{ik}\). For the mixed orbit, turns 17–18 verified that the gap modulo the signed Gram form on the corresponding 108 features was the single square \(\|e_1J_{22}uv\|_J^2\). The signed forms are implementable: the weighted sum of the diagonal feature squares is exactly \(r\|q\|^2\), canceled by a common visible mean shift. Adding enough of this diagonal makes the feature Gram positive definite. The checked mixed-face shifts were 6 on the visible mean and 52 on the hidden mean; the latter ensures positive definite off-face coefficients and does not enter \(k_L\). The coefficient checks used the original basis polynomial, not just the pair-symmetric slice. Thus the simultaneous size is \(169+4\cdot346=1553\). These are exact symbolic calculations, not Lean cone-representation theorems.

**Why the local construction cannot itself be a representation.** Consider
\[
x(t)=(1-t,1-t,1-t,1-t,t,-t(1-t),0,0).
\]
Exactly, \(p(x(t)+Y e_5)=4Y(t-1)^2\). For small \(t\), \(x(t)\) stays on the smooth boundary patch through \(x(0)\): the line root zero there is simple and the other roots are positive, so they remain positive locally. All four mixed blocks are invertible at \(x(0)\), hence on a short interval. If the direct sum represented the cone, the special block would have to be singular everywhere on that interval. Its determinant along \(x(t)\) is a polynomial and would therefore vanish at \(t=1\). But \(x(1)=e_4\), where that block is positive definite. This rules out the constructed direct sum, not an arbitrary pencil.

The compiled `faceGraph_oneBlock_exact` gives a related general restriction: on a coprime rational graph patch, if finitely many block determinants cover the patch by their zeros and each block's root cone is an outer bound, **one fixed block already has the exact root cone**. Thus distributing finite-order contact among different blocks is not the same as covering an open boundary patch exactly. The second-order residue comparison is exhausted as a stand-alone obstruction; what remains unresolved is an obstruction to, or construction of, that globally exact block.

**Compiled Lean text.** The following lemmas compiled in turns 3 and 19 in the supplied context. The direction-pair limit is formalized; its specialization to the matrix pencil and the Vámos calculations above were not formalized. No separate transitive axiom audit was performed.

```lean
open Set Filter
open scoped Topology

theorem faceSchur_minor (D v s t : ℝ) (hs : s ≠ 0) (ht : 0 < t) :
    (∀ a d : ℝ, 0 ≤ D * a ^ 2 + 2 * s * v * a * d + s ^ 2 * t * d ^ 2) ↔
      v ^ 2 ≤ t * D := by
  constructor
  · intro h
    have H : 0 ≤ (s ^ 2 * t) * (t * D - v ^ 2) := calc
      0 ≤ D * (s*t)^2 + 2*s*v*(s*t)*(-v) + s^2*t*(-v)^2 := h (s*t) (-v)
      _ = _ := by ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H (by positivity))
  · intro h a d
    have H : 0 ≤ t * (D*a^2 + 2*s*v*a*d + s^2*t*d^2) := calc
      0 ≤ (v*a + s*t*d)^2 + (t*D-v^2)*a^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
      _ = _ := by ring
    exact nonneg_of_mul_nonneg_right H ht

theorem faceSchur_pos_near {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (F : ℝ × Z → ℝ) (hF : Continuous F) (h0 : ∀ z, 0 < F (0,z)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ z, 0 < F (s,z) := by
  let K : Set (ℝ × Z) := (Icc (-1 : ℝ) 1 ×ˢ (univ : Set Z)) ∩ {q | F q ≤ 0}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_univ).inter_right (isClosed_le hF continuous_const)
  have hc : IsClosed (Prod.fst '' K) := (hK.image continuous_fst).isClosed
  have hn : (0 : ℝ) ∈ (Prod.fst '' K)ᶜ := by
    rintro ⟨⟨s,z⟩, hz, he⟩
    change s = 0 at he
    subst s
    exact (h0 z).not_ge hz.2
  filter_upwards [hc.isOpen_compl.mem_nhds hn,
    Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with s hs hI
  intro z
  by_contra! h
  exact hs ⟨(s,z), ⟨⟨hI, mem_univ z⟩, h⟩, rfl⟩

theorem faceSchur_threshold_limit {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (b c v : Z → ℝ) (hb : Continuous b) (hc : Continuous c) (hv : Continuous v)
    (hbpos : ∀ z, 0 < b z) (R : ℝ) (z₀ : Z)
    (hmax : ∀ z, v z ^ 2 ≤ R * b z) (he : v z₀ ^ 2 = R * b z₀)
    (g : ℝ → ℝ)
    (hg : ∀ s : ℝ, s ≠ 0 → ∀ t : ℝ, g s ≤ t ↔ ∀ (z : Z) (a d : ℝ),
      0 ≤ (b z + s*c z + s^2*t)*a^2 + 2*s*v z*a*d + s^2*t*d^2) :
    Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 R) := by
  have test (s t : ℝ) (hs : s ≠ 0) (ht : 0 < t) :
      g s ≤ t ↔ ∀ z, v z ^ 2 ≤ t * (b z + s*c z + s^2*t) := by
    rw [hg s hs t]
    exact forall_congr' fun z => faceSchur_minor _ _ s t hs ht
  have gn (s : ℝ) (hs : s ≠ 0) : 0 ≤ g s := by
    have h := ((hg s hs (g s)).1 le_rfl) z₀ 0 1
    have h' : 0 ≤ s^2 * g s := by simpa using h
    exact nonneg_of_mul_nonneg_right h' (by positivity)
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_left
    (show 0 ≤ R * b z₀ by rw [← he]; exact sq_nonneg _) (hbpos z₀)
  have hn : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hneg : l < 0
    · exact hn.mono fun s hs => hneg.trans_le (gn s hs)
    let t := (l + R) / 2
    have hlt : l < t := by dsimp [t]; linarith
    have ht : 0 < t := (le_of_not_gt hneg).trans_lt hlt
    have htR : t < R := by dsimp [t]; linarith
    let F : ℝ → ℝ := fun s => v z₀ ^ 2 - t*(b z₀ + s*c z₀ + s^2*t)
    have hF : Continuous F := by dsimp [F]; fun_prop
    have h0 : 0 < F 0 := by
      simpa [F, he] using sub_pos.mpr (mul_lt_mul_of_pos_right htR (hbpos z₀))
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < F s := (isOpen_lt continuous_const hF).mem_nhds h0
    filter_upwards [hn, hnear.filter_mono nhdsWithin_le_nhds] with s hs hp
    exact hlt.trans (lt_of_not_ge fun h =>
      (not_le_of_gt (sub_pos.mp hp)) (((test s t hs ht).1 h) z₀))
  · intro l hl
    let t := (R + l) / 2
    have htR : R < t := by dsimp [t]; linarith
    have ht : 0 < t := hR.trans_lt htR
    have htl : t < l := by dsimp [t]; linarith
    let F : ℝ × Z → ℝ := fun q => t*(b q.2 + q.1*c q.2 + q.1^2*t) - v q.2 ^ 2
    have hF : Continuous F := by dsimp [F]; fun_prop
    have h0 (z : Z) : 0 < F (0,z) := by
      simpa [F] using sub_pos.mpr ((hmax z).trans_lt (mul_lt_mul_of_pos_right htR (hbpos z)))
    filter_upwards [hn, (faceSchur_pos_near F hF h0).filter_mono nhdsWithin_le_nhds]
      with s hs hp
    exact ((test s t hs ht).2 (fun z => (sub_pos.mp (hp z)).le)).trans_lt htl

theorem faceGraph_singleBlock {ι β : Type} [Fintype β]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : β → Polynomial (MvPolynomial ι ℝ))
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hcover : ∀ x ∈ Set.univ.pi s, ∃ i,
      (D i).eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0) :
    ∃ i, ∀ (K : Type) [Field K] (f : MvPolynomial ι ℝ →+* K), f a ≠ 0 →
      (D i).eval₂ f (-(f b) / f a) = 0 := by
  classical
  choose n c hc using fun i : β => graph_clear_denominators a b (D i)
  have hz : (∏ i, c i) = 0 := by
    apply MvPolynomial.funext_set s hs
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    have hh := hc i ℝ (MvPolynomial.eval x) (ha x hx)
    rw [hi, zero_mul] at hh
    simp only [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hh.symm
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨i, ?_⟩
  intro K _ f hf
  have hh := hc i K f hf
  rw [hi, map_zero, mul_eq_zero] at hh
  exact hh.resolve_right (pow_ne_zero _ hf)

theorem faceCone_subset_of_dvd {ι : Type} {p q : MvPolynomial ι ℝ}
    (e : ι → ℝ) (h : p ∣ q) :
    hyperbolicityCone q e ⊆ hyperbolicityCone p e := by
  obtain ⟨r, rfl⟩ := h
  intro x hx t ht
  apply hx t
  have hm : linePolynomial (p * r) e x =
      linePolynomial p e x * linePolynomial r e x := by
    exact map_mul (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) p r
  rw [hm, map_mul, ht, zero_mul]

theorem faceGraph_oneBlock_exact {ι β J : Type} [Fintype β]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : β → Polynomial (MvPolynomial ι ℝ))
    (hab : IsRelPrime a b)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hcover : ∀ x ∈ Set.univ.pi s, ∃ i,
      (D i).eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0)
    (φ : Polynomial (MvPolynomial ι ℝ) →+* MvPolynomial J ℝ) (e : J → ℝ)
    (hout : ∀ i, hyperbolicityCone (φ (Polynomial.C a * Polynomial.X + Polynomial.C b)) e
      ⊆ hyperbolicityCone (φ (D i)) e) :
    ∃ i, hyperbolicityCone (φ (D i)) e =
      hyperbolicityCone (φ (Polynomial.C a * Polynomial.X + Polynomial.C b)) e := by
  obtain ⟨i, hi⟩ := faceGraph_singleBlock s hs a b D ha hcover
  have hd := rational_graph_dvd s hs a b (D i) hab ha
    (fun x hx => hi ℝ (MvPolynomial.eval x) (ha x hx))
  exact ⟨i, Set.Subset.antisymm (faceCone_subset_of_dvd e (map_dvd φ hd)) (hout i)⟩
```
