REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The marked-pencil gluing identity is Lean-verified for nonzero PSD marks of arbitrary rank.** The two-cubic determinant check also succeeds, including the term involving the retained mark. There is a global cone-equality argument for the glued polynomial, not just a threshold identity on a positive patch; the application of the checked lemmas to `Problem.hyperbolicityCone` is informal.

**Global gluing result.** Let \(F(s,x)=s a(x)+b(x)\) and \(G(t,y)=t c(y)+d(y)\) be homogeneous, hyperbolic in directions \(e_F=(\alpha,e)\) and \(e_G=(\beta,f)\), respectively. Suppose their cones are represented by \(H(x)+sA\) and \(J(y)+tC\), with nonzero PSD \(A,C\). Then
\[
Q(z,x,y)=z\,a(x)c(y)+b(x)c(y)+a(x)d(y)
\]
is hyperbolic in direction \(e_Q=(\alpha+\beta,e,f)\), and its cone is represented by
\[
H(x)\otimes C+A\otimes J(y)+zA\otimes C.
\]
Neither input determinant has to equal the polynomial it represents. Here is the argument.

1. Normalize signs so that \(F(e_F),G(e_G)>0\); this does not change any cone. Use the **plus-line** convention: membership of \(X\) is equivalent to all roots of \(u\mapsto F(X+u e_F)\) being nonpositive, since homogeneity negates the roots in the formal convention. The negative marked unit vector is outside the first cone because \(-A\) is not PSD. In particular \(F\) is not constant. Writing \(k=\deg F\), its plus-line there is \(u^{k-1}(uF(e_F)-a(e))\). It must have a positive root, so \(a(e)>0\). Likewise \(c(f)>0\). Thus \(Q\) is homogeneous of degree \(\deg F+\deg G-1\) and \(Q(e_Q)=F(e_F)c(f)+a(e)G(e_G)>0\).
2. Fix **arbitrary** real \(x,y\). Write \(a_u=a(x+ue)\), \(c_u=c(y+uf)\), \(F_s(u)=F(s+\alpha u,x+ue)\), and \(G_t(u)=G(t+\beta u,y+uf)\). Every \(F_s\) for real \(s\) is real-rooted with fixed degree and fixed positive leading coefficient. The checked `glue_marked_slope_nonzero` implies that \(a_u\ne0\) in the upper half-plane: its factorization hypothesis follows by factoring \(F_s\), and \(a_u\) is not the zero polynomial since its leading coefficient is \(a(e)>0\). There \(F_0(u)/a_u\) cannot be real, since its negative would be a real \(s\) with \(F_s(u)=0\). Its imaginary part has constant sign by connectedness. At \(u=iR\) as \(R\to+\infty\), the ratio is \((F(e_F)/a(e))iR+O(1)\), so the sign is positive. The same holds for \(G_0(u)/c_u\). Consequently the plus-line of \(Q\), namely \(a_uc_u(z+F_0(u)/a_u+G_0(u)/c_u)\), has no upper root for real \(z\). Conjugation rules out lower roots. This proves hyperbolicity.
3. Let \(T(s)\) be the largest root of \(F_s\). It is continuous: along any converging sequence of \(s\)'s the monic coefficients converge, the sorted real root tuples are bounded by the coefficient root bound, and every convergent subsequence of tuples gives, by multiplication of the factors, the unique sorted tuple for the limit polynomial. By translation of roots and the assumed cone representation,
   \[
   T(s)\le r\quad\Longleftrightarrow\quad H(x)+sA+r\bigl(H(e)+\alpha A\bigr)\succeq0 .
   \]
   Thus \(T\) is antitone. For each fixed \(r\), testing on any \(v\) with \(v^\top A v>0\) makes the right side false for sufficiently negative \(s\); hence \(T\) is unbounded above. Moreover \(F_s(T(s))=0\) and \(F_s(u)>0\) for \(u>T(s)\), by its leading sign. These are precisely the checked `GlueRay` hypotheses. The largest root \(U(t)\) of \(G_t\) satisfies them too.
4. For fixed \(z\), continuity, antitonicity and unboundedness give a split \(s+t=z\) with \(T(s)=U(t)=r\). At \(r\), the plus-line \(Q_z=F_s c+a G_t\) vanishes. For \(u>r\), choose \(s'<s\) with \(T(s')=u\) by the intermediate value theorem. Then \((s-s')a_u=F_s(u)-F_{s'}(u)>0\); likewise \(c_u>0\). Both summands of \(Q_z(u)\) are therefore positive. So \(r\) is its largest root. For any other split \(s'+t'=z\), either \(s'\le s\) or \(t'\le t\), giving \(\max(T(s'),U(t'))\ge r\). It follows that \(r\le0\) iff some split has **both** input largest roots nonpositive. By the input representations this is exactly feasibility of the split PSD constraints, and `marked_kronecker_psd_iff` eliminates the split. This also covers boundary points, with no division by \(a(x)\) or \(c(y)\) there.

**Exact benchmark.** For the two graph cubics, let \(j=(1,1,1)^\top\). The seven weighted columns are the three columns of \(I\otimes j\), the three of \(j\otimes I\), and \(j\otimes j\), with weights \(x_1,x_2,x_3,y_1,y_2,y_3,z\). Their span has dimension five. The exact five-column Gram determinants are \(81\) when the omitted pair consists of the last column and any other column, or one column from each triple; all others are zero. Cauchy–Binet thus gives the determinant on the fixed five-dimensional span as
\[
81\bigl(e_5(x_1,x_2,x_3,y_1,y_2,y_3)+z\,e_2(x_1,x_2,x_3)e_2(y_1,y_2,y_3)\bigr).
\]
At unmarked coordinates all one and \(z=0\), the six retained columns span, so this compression is positive definite there.

**Limit.** Turn 7's `glueRay_of_marked_pencil_section` did not compile: `ℝ≥0` was parsed as a comparison involving `Type`, and the Lipschitz proof also failed in that ill-typed context. I do not count it as checked. The closure result is useful for decomposable inputs; there is no argument here that arbitrary homogeneous multiaffine stable inputs admit such a decomposition, nor an obstruction to their having pencils.

**Checked Lean text.** The following are the successful Turn 2, 4, and 6 blocks, respectively. They compiled separately without `sorry`; no separate transitive axiom audit was run.

```lean
open scoped Kronecker

theorem glue_scalar_thresholds {V W : Type*}
    (h a : V → ℝ) (j c : W → ℝ) (z : ℝ)
    (ha : ∀ v, 0 ≤ a v) (hc : ∀ w, 0 ≤ c w)
    (ha' : ∃ v, 0 < a v) (hc' : ∃ w, 0 < c w) :
    (∀ v w, 0 ≤ h v * c w + a v * j w + z * a v * c w) ↔
      ∃ s t : ℝ, s + t = z ∧ (∀ v, 0 ≤ h v + s * a v) ∧
        (∀ w, 0 ≤ j w + t * c w) := by
  constructor
  · intro hp
    obtain ⟨v₀, hv₀⟩ := ha'
    obtain ⟨w₀, hw₀⟩ := hc'
    let S : Set ℝ := {r | ∃ v, 0 < a v ∧ r = -h v / a v}
    have hn : S.Nonempty := ⟨_, v₀, hv₀, rfl⟩
    have hu (w : W) (hw : 0 < c w) :
        (z * c w + j w) / c w ∈ upperBounds S := by
      rintro r ⟨v, hv, rfl⟩
      exact (div_le_div_iff₀ hv hw).2 (by nlinarith only [hp v w])
    have hb : BddAbove S := ⟨_, hu w₀ hw₀⟩
    refine ⟨sSup S, z - sSup S, by ring, ?_, ?_⟩
    · intro v
      obtain hv | hv := (ha v).eq_or_lt
      · have hh := hp v w₀
        rw [← hv] at hh ⊢
        simpa using (nonneg_of_mul_nonneg_left (by simpa using hh : 0 ≤ h v * c w₀) hw₀)
      · have he : -h v / a v ∈ S := ⟨v, hv, rfl⟩
        linarith only [(div_le_iff₀ hv).1 (le_csSup hb he)]
    · intro w
      obtain hw | hw := (hc w).eq_or_lt
      · have hh := hp v₀ w
        rw [← hw] at hh ⊢
        simpa using (nonneg_of_mul_nonneg_right (by simpa using hh : 0 ≤ a v₀ * j w) hv₀)
      · have he := (le_div_iff₀ hw).1 (csSup_le hn (hu w hw))
        nlinarith only [he]
  · rintro ⟨s, t, rfl, hs, ht⟩ v w
    nlinarith only [mul_nonneg (hs v) (hc w), mul_nonneg (ha v) (ht w)]

def glueQ {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * M i j * v j

theorem glueQ_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) :
    glueQ M v = dotProduct (star v) (M.mulVec v) := by
  simp [glueQ, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem glueQ_add {n : Type*} [Fintype n] (M N : Matrix n n ℝ) (v : n → ℝ) :
    glueQ (M + N) v = glueQ M v + glueQ N v := by
  simp [glueQ, mul_add, add_mul, Finset.sum_add_distrib]

theorem glueQ_smul {n : Type*} [Fintype n] (s : ℝ) (M : Matrix n n ℝ) (v : n → ℝ) :
    glueQ (s • M) v = s * glueQ M v := by
  simp only [glueQ, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem glueQ_kron {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n n ℝ) (N : Matrix m m ℝ) (v : n → ℝ) (w : m → ℝ) :
    glueQ (M ⊗ₖ N) (fun k => v k.1 * w k.2) = glueQ M v * glueQ N w := by
  simp only [glueQ, Fintype.sum_prod_type, Matrix.kronecker_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem glueQ_exists_pos {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (hn : A ≠ 0) : ∃ v, 0 < glueQ A v := by
  classical
  by_contra! h
  have hz (v : n → ℝ) : glueQ A v = 0 :=
    le_antisymm (h v) (glueQ_eq A v ▸ hA.dotProduct_mulVec_nonneg v)
  have hd (i : n) : A i i = 0 := by
    simpa [glueQ, ite_mul, mul_ite] using hz (fun k => if k = i then 1 else 0)
  apply hn
  ext i j
  have hij := hz (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0))
  simp [glueQ, add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib, hd] at hij
  have hs := congrFun (congrFun hA.isHermitian i) j
  change A j i = A i j at hs
  change A i j = 0
  linarith

theorem glue_shift_psd {n : Type*} [Fintype n] {H A : Matrix n n ℝ}
    (hH : H.IsSymm) (hA : A.PosSemidef) (s : ℝ)
    (hp : ∀ v, 0 ≤ glueQ H v + s * glueQ A v) : (H + s • A).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have hh := congrFun (congrFun hH i) j
    have ha := congrFun (congrFun hA.isHermitian i) j
    change H j i = H i j at hh
    change A j i = A i j at ha
    change H j i + s * A j i = H i j + s * A i j
    rw [hh, ha]
  · intro v
    simpa only [← glueQ_eq, glueQ_add, glueQ_smul] using (show 0 ≤ glueQ (H + s • A) v by
      simpa only [glueQ_add, glueQ_smul] using hp v)

theorem marked_kronecker_psd_iff {n m : Type*} [Fintype n] [Fintype m]
    (H A : Matrix n n ℝ) (J C : Matrix m m ℝ) (z : ℝ)
    (hH : H.IsSymm) (hJ : J.IsSymm) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hnA : A ≠ 0) (hnC : C ≠ 0) :
    ((H ⊗ₖ C) + (A ⊗ₖ J) + z • (A ⊗ₖ C)).PosSemidef ↔
      ∃ s t : ℝ, s + t = z ∧ (H + s • A).PosSemidef ∧ (J + t • C).PosSemidef := by
  constructor
  · intro hp
    have hp' (v : n → ℝ) (w : m → ℝ) :
        0 ≤ glueQ H v * glueQ C w + glueQ A v * glueQ J w + z * glueQ A v * glueQ C w := by
      have he := hp.dotProduct_mulVec_nonneg (fun k => v k.1 * w k.2)
      simpa only [← glueQ_eq, glueQ_add, glueQ_smul, glueQ_kron, mul_assoc] using he
    obtain ⟨s,t,he,hs,ht⟩ := (glue_scalar_thresholds _ _ _ _ z
      (fun v => glueQ_eq A v ▸ hA.dotProduct_mulVec_nonneg v)
      (fun w => glueQ_eq C w ▸ hC.dotProduct_mulVec_nonneg w)
      (glueQ_exists_pos hA hnA) (glueQ_exists_pos hC hnC)).1 hp'
    exact ⟨s,t,he,glue_shift_psd hH hA s hs,glue_shift_psd hJ hC t ht⟩
  · rintro ⟨s,t,rfl,hs,ht⟩
    simpa only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
      Matrix.kronecker_smul, add_smul, add_assoc, add_left_comm, add_comm] using
      (hs.kronecker hC).add (hA.kronecker ht)
```

```lean
structure GlueRay (a b : ℝ → ℝ) where
  top : ℝ → ℝ
  cont : Continuous top
  anti : Antitone top
  unbounded : ∀ M : ℝ, ∃ s, M ≤ top s
  root : ∀ s, b (top s) + s * a (top s) = 0
  above : ∀ s r, top s < r → 0 < b r + s * a r

theorem GlueRay.slope_pos {a b : ℝ → ℝ} (F : GlueRay a b) {s r : ℝ}
    (hr : F.top s < r) : 0 < a r := by
  obtain ⟨l, hl⟩ := F.unbounded r
  have hls : l ≤ s := by
    by_contra! h
    exact (not_lt_of_ge (F.anti h.le)) (hr.trans_le hl)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hls F.cont.continuousOn ⟨hr.le, hl⟩
  have hzero := F.root t
  rw [he] at hzero
  by_contra! h
  have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h
  nlinarith only [hh, hzero, F.above s r hr]

theorem GlueRay.align {a b c d : ℝ → ℝ} (F : GlueRay a b) (G : GlueRay c d) (z : ℝ) :
    ∃ s : ℝ, F.top s = G.top (z - s) := by
  obtain ⟨l, hl⟩ := F.unbounded (G.top z)
  obtain ⟨u, hu⟩ := G.unbounded (F.top 0)
  let L := min l 0
  let U := max (z - u) 0
  have hL : L ≤ 0 := min_le_right _ _
  have hU : 0 ≤ U := le_max_right _ _
  have h1 : G.top (z - L) ≤ F.top L :=
    (G.anti (by linarith)).trans (hl.trans (F.anti (min_le_left _ _)))
  have hz : z - U ≤ u := by
    have := le_max_left (z - u) 0
    dsimp [U]
    linarith
  have h2 : F.top U ≤ G.top (z - U) := (F.anti hU).trans (hu.trans (G.anti hz))
  have hcont : Continuous (fun s => F.top s - G.top (z - s)) :=
    F.cont.sub (G.cont.comp (continuous_const.sub continuous_id))
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (hL.trans hU) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F.top U - G.top (z - U)) (F.top L - G.top (z - L)) from
      ⟨sub_nonpos.mpr h2, sub_nonneg.mpr h1⟩)
  exact ⟨s, sub_eq_zero.mp hs⟩

theorem glue_ray_largest_root {a b c d : ℝ → ℝ} (F : GlueRay a b) (G : GlueRay c d)
    (z : ℝ) :
    ∃ s t r : ℝ, s + t = z ∧ F.top s = r ∧ G.top t = r ∧
      z * a r * c r + b r * c r + a r * d r = 0 ∧
      (∀ u > r, 0 < z * a u * c u + b u * c u + a u * d u) ∧
      (∀ s' t' : ℝ, s' + t' = z → r ≤ max (F.top s') (G.top t')) := by
  obtain ⟨s, hs⟩ := F.align G z
  let t := z - s
  let r := F.top s
  have ht : G.top t = r := hs.symm
  have he : s + t = z := by dsimp [t]; ring
  refine ⟨s,t,r,he,rfl,ht,?_,?_,?_⟩
  · have h1 : b r + s * a r = 0 := F.root s
    have h2 := G.root t
    rw [ht] at h2
    rw [← he]
    linear_combination c r * h1 + a r * h2
  · intro u hu
    have htu : G.top t < u := ht ▸ hu
    have hp := mul_pos (F.above s u hu) (G.slope_pos htu)
    have hq := mul_pos (F.slope_pos hu) (G.above t u htu)
    rw [← he]
    nlinarith only [hp, hq]
  · intro s' t' hz
    rcases le_total s' s with h | h
    · exact (F.anti h).trans (le_max_left _ _)
    · rw [← ht]
      exact (G.anti (show t' ≤ t by linarith)).trans (le_max_right _ _)

theorem glue_ray_no_positive_root_iff {a b c d : ℝ → ℝ} (F : GlueRay a b)
    (G : GlueRay c d) (z : ℝ) :
    (∀ u : ℝ, 0 < u → z * a u * c u + b u * c u + a u * d u ≠ 0) ↔
      ∃ s t : ℝ, s + t = z ∧ F.top s ≤ 0 ∧ G.top t ≤ 0 := by
  obtain ⟨s,t,r,he,hf,hg,hzero,hpos,hmin⟩ := glue_ray_largest_root F G z
  constructor
  · intro h
    have hr : r ≤ 0 := le_of_not_gt (fun hp => h r hp hzero)
    exact ⟨s,t,he,hf.trans_le hr,hg.trans_le hr⟩
  · rintro ⟨u,v,huv,hu,hv⟩ w hw
    exact (hpos w (((hmin u v huv).trans (max_le hu hv)).trans_lt hw)).ne'
```

```lean
theorem glue_root_distance_bound (u v : ℂ) (hu : 0 < u.im) (r : ℝ) :
    ‖v - (r : ℂ)‖ ≤ (1 + ‖v - u‖ / u.im) * ‖u - (r : ℂ)‖ := by
  have hi : u.im ≤ ‖u - (r : ℂ)‖ := by
    simpa [abs_of_pos hu] using Complex.abs_im_le_norm (u - (r : ℂ))
  have hm := mul_le_mul_of_nonneg_left hi (div_nonneg (norm_nonneg (v - u)) hu.le)
  rw [div_mul_cancel₀ _ hu.ne'] at hm
  calc
    ‖v - (r : ℂ)‖ = ‖(v - u) + (u - (r : ℂ))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖v - u‖ + ‖u - (r : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [hm]

theorem glue_marked_slope_nonzero {n : ℕ} (a b : ℂ → ℂ)
    (hfactor : ∀ s : ℝ, ∃ k : ℂ, ∃ R : Fin n → ℝ, ∀ w : ℂ,
      b w + (s : ℂ) * a w = k * ∏ i, (w - (R i : ℂ)))
    (ha : ∃ v, a v ≠ 0) {u : ℂ} (hu : 0 < u.im) : a u ≠ 0 := by
  classical
  intro hz
  obtain ⟨v, hv⟩ := ha
  let K := 1 + ‖v - u‖ / u.im
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let B := K ^ n * ‖b u‖
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hK _) (norm_nonneg _)
  have bound (s : ℝ) : ‖b v + (s : ℂ) * a v‖ ≤ B := by
    obtain ⟨k, R, hR⟩ := hfactor s
    have hu' : b u = k * ∏ i, (u - (R i : ℂ)) := by simpa [hz] using hR u
    have aux (S : Finset (Fin n)) :
        (∏ i ∈ S, ‖v - (R i : ℂ)‖) ≤ ∏ i ∈ S, (K * ‖u - (R i : ℂ)‖) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (glue_root_distance_bound u v hu (R i)) ih
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hK (norm_nonneg _))
    dsimp [B]
    rw [hR v, hu']
    simp only [norm_mul, norm_prod]
    simpa [Finset.prod_mul_distrib, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (aux Finset.univ) (norm_nonneg k)
  have hv' : 0 < ‖a v‖ := norm_pos_iff.mpr hv
  let s := (B + ‖b v‖ + 1) / ‖a v‖
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have he : s * ‖a v‖ = B + ‖b v‖ + 1 := div_mul_cancel₀ _ hv'.ne'
  have hl : s * ‖a v‖ ≤ B + ‖b v‖ := calc
    s * ‖a v‖ = ‖(s : ℂ) * a v‖ := by simp [abs_of_nonneg hs]
    _ = ‖(b v + (s : ℂ) * a v) - b v‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖b v + (s : ℂ) * a v‖ + ‖b v‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (bound s) le_rfl
  linarith only [he, hl]

theorem glue_marked_ratio_im_pos (a b : ℂ) (ha : a ≠ 0)
    (h : ∀ w : ℂ, 0 ≤ w.im → b + w * a ≠ 0) : 0 < (b / a).im := by
  by_contra! hle
  apply h (-(b / a)) (by simpa using hle)
  rw [neg_mul, div_mul_cancel₀ _ ha]
  ring

theorem glue_marked_no_upper_root {n m : ℕ} (a b c d : ℂ → ℂ)
    (hF : ∀ s : ℝ, ∃ k : ℂ, ∃ R : Fin n → ℝ, ∀ w : ℂ,
      b w + (s : ℂ) * a w = k * ∏ i, (w - (R i : ℂ)))
    (hG : ∀ t : ℝ, ∃ k : ℂ, ∃ R : Fin m → ℝ, ∀ w : ℂ,
      d w + (t : ℂ) * c w = k * ∏ i, (w - (R i : ℂ)))
    (ha : ∃ v, a v ≠ 0) (hc : ∃ v, c v ≠ 0)
    (hFst : ∀ u w : ℂ, 0 < u.im → 0 ≤ w.im → b u + w * a u ≠ 0)
    (hGst : ∀ u w : ℂ, 0 < u.im → 0 ≤ w.im → d u + w * c u ≠ 0)
    (z : ℂ) (hz : 0 ≤ z.im) {u : ℂ} (hu : 0 < u.im) :
    z * a u * c u + b u * c u + a u * d u ≠ 0 := by
  have hA := glue_marked_slope_nonzero a b hF ha hu
  have hC := glue_marked_slope_nonzero c d hG hc hu
  have h₁ := glue_marked_ratio_im_pos _ _ hA (fun w => hFst u w hu)
  have h₂ := glue_marked_ratio_im_pos _ _ hC (fun w => hGst u w hu)
  have he : z + b u / a u + d u / c u ≠ 0 := by
    intro heq
    have hi := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.zero_im] at hi
    linarith
  intro heq
  apply he
  field_simp [hA, hC]
  linear_combination heq
```
