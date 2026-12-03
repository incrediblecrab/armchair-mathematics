REPORT:

**The dimension-20 product gives a strict counterexample on paper. I did not prove `answer_notP` in Lean.** The translated-simplex overlap formula and the Fubini extrusion identity in product coordinates both compiled without `sorry`. The hyperplane normalization lemmas also elaborated. The main missing Lean step is transporting the extrusion identity to an arbitrary unit direction in the formal statement’s `E d`.

**Counterexample by translation overlap.** Write \(T=T_m\), \(V_m=|T_m|=1/m!\), and
\[
 A(v)=\sum_i(v_i)^+,\qquad B(v)=\sum_i(-v_i)^+,\qquad
 \gamma(v)=\max(A(v),B(v)).
\]
The coordinate description of \(T_m\) is \(x_i\ge0,\ \sum_i x_i\le1\): the coordinates are the weights on the nonzero vertices, and the remaining weight is on the origin. Its volume follows by slicing at the last coordinate \(s\): the section is \((1-s)T_{m-1}\), so \(V_m=V_{m-1}\int_0^1(1-s)^{m-1}\,ds=V_{m-1}/m\), starting with \(V_1=1\).

For compact convex \(K\), unit \(u\), and \(t>0\), let \(S_t=K+[0,tu]\) and \(p_K(u)=\mathrm{projectionVolume}(K,u)\). Then
\[
 |S_t|=|K|+t\,p_K(u). \tag{1}
\]
Indeed, choose orthonormal coordinates \(x=y+su\), with \(y\in u^\perp\). A nonempty fiber of \(K\) is a compact interval \([a,b]\), and the corresponding fiber of \(S_t\) is \([a,b+t]\). This increases length by exactly \(t\), including when \(a=b\); empty fibers remain empty. All the sets being measured are compact. Fubini gives (1), since the base points of nonempty fibers constitute exactly the orthogonal projection, and Lebesgue measure in the orthonormal base coordinates is the specified normalized Hausdorff measure. In particular every \(p_K(u)\) is finite. The defining inequalities at the positive and negative coordinate vectors then bound every coordinate of \(\Pi K\); thus this closed set also has finite volume. This matters when using `ENNReal.toReal`.

For \(t\gamma(v)<1\), the simplex intersection has the exact description
\[
 T\cap(T+tv)=t v^+ +(1-t\gamma(v))T. \tag{2}
\]
In fact its coordinate lower bounds are \(x_i\ge t(v_i)^+\). After subtracting \(t v^+\), the two coordinate-sum upper bounds become \(1-tA(v)\) and \(1-tB(v)\). Their minimum is \(1-t\gamma(v)\).

Take \(K=T_m\times T_m\), in \(\mathbb R^{2m}\) by coordinate concatenation. It is compact and convex and has nonempty interior, since strict coordinate and sum inequalities hold in each factor at \((1/(2m),\ldots,1/(2m))\). For unit \(u=(v,w)\), the translated intersection factors as a Cartesian product. Equation (2) gives, for all sufficiently small \(t>0\),
\[
 |K\cap(K+tu)|=V_m^2(1-t\gamma(v))^m(1-t\gamma(w))^m .
\]
Since \(K\cup(K+tu)\subseteq S_t\), inclusion-exclusion and (1) imply
\[
 t\,p_K(u)\ \ge\ |K|-|K\cap(K+tu)|.
\]
Divide by \(t\) and take the right limit at zero. The coefficient of \(t\) in the product of the two polynomial factors is \(-m(\gamma(v)+\gamma(w))\). Hence
\[
 p_K(v,w)\ge m V_m^2(\gamma(v)+\gamma(w)). \tag{3}
\]

For the comparison simplex, only an *upper* bound is needed. If \(x=y+su\) with \(y\in T_m\) and \(0\le s\le t\), then \(x+t u^-\) has nonnegative coordinates and their sum is at most
\[
 1+tB(u)+t\max\!\left(\sum_i u_i,0\right)=1+t\gamma(u).
\]
Thus \(T_m+[0,tu]\subseteq -tu^-+(1+t\gamma(u))T_m\). Applying (1), subtracting \(V_m\), dividing by \(t\), and taking the right limit gives
\[
 p_{T_m}(u)\le mV_m\gamma(u). \tag{4}
\]

Let \(Q_m=[0,1]^m+[-\mathbf1,0]\), where the second term is a segment. Its support function is
\[
 h_{Q_m}(v)=A(v)+\max\!\left(-\sum_i v_i,0\right)=\gamma(v).
\]
Its volume is \(m+1\). Indeed, its part with nonnegative coordinates is the unit cube. In the rest choose an index \(j\) of a minimum coordinate. The piece at \(j\) is described by \(-1\le x_j<0\) and \(0\le x_i-x_j\le1\) for \(i\ne j\): the reverse inclusion follows by adding \(-x_j\) to every coordinate to obtain a point of the cube. This piece has volume one by slicing at \(x_j\); ties lie in finitely many null hyperplanes.

By (3), every point of \(mV_m^2(Q_m\times Q_m)\) satisfies all defining inequalities for \(\Pi K\). By (4), every point of \(\Pi T_m\) satisfies the support inequalities for \(mV_m Q_m\), hence belongs to it by separation from a compact convex set. Taking volumes and dividing by the positive denominators yields
\[
 R(T_m\times T_m)\ \ge\ \big((m+1)m^m V_m\big)^2,\qquad
 R(T_d)\ \le\ (d+1)d^d V_d .
\]
At \(m=10,\ d=20\), the quotient of the **lower bound** on the product by the **upper bound** on the comparison simplex is
\[
 \frac{121\binom{20}{10}}{21\cdot2^{20}}
 =\frac{22\,355\,476}{22\,020\,096}>1.
\]
Thus the argument does not require either bound to be an equality.

**Lean record.** The following overlap block compiled in turn 3. In particular, its last theorem is a volume identity, not merely a set identity.

```lean
open scoped Pointwise

def coordSimplex (m : ℕ) (r : ℝ) : Set (E m) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}

noncomputable def posPart {m : ℕ} (v : E m) : E m :=
  WithLp.toLp 2 (fun i => max (v i) 0)

noncomputable def gamma {m : ℕ} (v : E m) : ℝ :=
  max (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)

theorem simplex_eq_coordSimplex (m : ℕ) : simplex m = coordSimplex m 1 := by
  classical
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨i, rfl⟩
      · simp [coordSimplex]
      · constructor
        · intro j
          rw [EuclideanSpace.single_apply]
          split <;> norm_num
        · simp
    · intro x hx y hy a b ha hb hab
      change (∀ i, 0 ≤ a * x i + b * y i) ∧ ∑ i, (a * x i + b * y i) ≤ 1
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by simpa using hab)
  · intro x hx
    let w : Option (Fin m) → ℝ
      | none => 1 - ∑ i, x i
      | some i => x i
    let z : Option (Fin m) → E m
      | none => 0
      | some i => EuclideanSpace.single i 1
    have hw (i : Option (Fin m)) : 0 ≤ w i := by
      cases i with
      | none => exact sub_nonneg.mpr hx.2
      | some i => exact hx.1 i
    have hz (i : Option (Fin m)) : z i ∈ simplex m := by
      apply subset_convexHull ℝ _
      cases i with
      | none => exact Set.mem_insert _ _
      | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    have h := (convex_convexHull ℝ
      (insert (0 : E m) (range fun i : Fin m => EuclideanSpace.single i (1 : ℝ)))).sum_mem
      (t := Finset.univ) (w := w) (z := z) (fun i _ => hw i)
      (by simp [Fintype.sum_option, w]) (fun i _ => hz i)
    have heval {ι : Type} (s : Finset ι) (f : ι → E m) (j : Fin m) :
        (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change f i j + (∑ k ∈ s, f k) j = _
        rw [ih]
    have he : ∑ i, w i • z i = x := by
      ext j
      rw [heval, Fintype.sum_option]
      change ((1 - ∑ i, x i) • (0 : E m)) j +
        ∑ i : Fin m, x i * (EuclideanSpace.single i (1 : ℝ)) j = x j
      simp [EuclideanSpace.single_apply, mul_ite]
    rw [he] at h
    exact h

theorem coordSimplex_eq_dilate {m : ℕ} {r : ℝ} (hr : 0 < r) :
    coordSimplex m r = (fun x : E m => r • x) '' simplex m := by
  rw [simplex_eq_coordSimplex]
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ⟨fun i => mul_nonneg (inv_nonneg.mpr hr.le) (hx.1 i), ?_⟩, ?_⟩
    · change ∑ i, r⁻¹ * x i ≤ 1
      rw [← Finset.mul_sum]
      calc
        _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · simp [smul_smul, hr.ne']
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => mul_nonneg hr.le (hy.1 i), ?_⟩
    change ∑ i, r * y i ≤ r
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left hy.2 hr.le

theorem coordSimplex_overlap {m : ℕ} (v : E m) :
    coordSimplex m 1 ∩ ((fun y : E m => v + y) '' coordSimplex m 1) =
      (fun y : E m => posPart v + y) '' coordSimplex m (1 - gamma v) := by
  ext x
  have shift_mem (w : E m) (r : ℝ) :
      x ∈ (fun y : E m => w + y) '' coordSimplex m r ↔
        x - w ∈ coordSimplex m r := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨x - w, h, by abel⟩
  rw [Set.mem_inter_iff, shift_mem, shift_mem]
  change (((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1) ∧
    ((∀ i, 0 ≤ x i - v i) ∧ ∑ i, (x i - v i) ≤ 1)) ↔
    ((∀ i, 0 ≤ x i - max (v i) 0) ∧
      ∑ i, (x i - max (v i) 0) ≤ 1 - gamma v)
  have hs : ∑ i, v i = (∑ i, max (v i) 0) - ∑ i, max (-(v i)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  simp only [Finset.sum_sub_distrib, hs, gamma]
  constructor
  · rintro ⟨⟨hx, hX⟩, ⟨hz, hZ⟩⟩
    refine ⟨fun i => sub_nonneg.mpr (max_le (sub_nonneg.mp (hz i)) (hx i)), ?_⟩
    rcases le_total (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · rintro ⟨hy, hY⟩
    have hc (i) := max_le_iff.mp (sub_nonneg.mp (hy i))
    have hP := le_max_left (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)
    have hN := le_max_right (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)
    exact ⟨⟨fun i => (hc i).2, by linarith⟩,
      ⟨fun i => sub_nonneg.mpr (hc i).1, by linarith⟩⟩

theorem bodyVolume_translate {m : ℕ} (a : E m) (s : Set (E m)) :
    bodyVolume ((fun y : E m => a + y) '' s) = bodyVolume s := by
  have he : (fun y : E m => a + y) '' s = (fun y : E m => -a + y) ⁻¹' s := by
    ext x
    change (∃ y ∈ s, a + y = x) ↔ -a + x ∈ s
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨_, hx, by simp⟩
  simp only [bodyVolume, he, measure_preimage_add]

theorem simplex_overlap_volume {m : ℕ} (v : E m) (hv : gamma v < 1) :
    bodyVolume (simplex m ∩ ((fun y : E m => v + y) '' simplex m)) =
      (1 - gamma v) ^ m * bodyVolume (simplex m) := by
  have h := coordSimplex_overlap v
  rw [← simplex_eq_coordSimplex, coordSimplex_eq_dilate (sub_pos.mpr hv)] at h
  rw [h, bodyVolume_translate]
  change (volume ((1 - gamma v) • simplex m)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr hv.le), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hv.le) _)]
  simp [E, bodyVolume]

theorem simplex_prod_overlap_volume {m : ℕ} (v w : E m)
    (hv : gamma v < 1) (hw : gamma w < 1) :
    (volume ((simplex m ×ˢ simplex m) ∩
      ((fun y : E m × E m => (v,w) + y) '' (simplex m ×ˢ simplex m)))).toReal =
      bodyVolume (simplex m) ^ 2 * (1 - gamma v) ^ m * (1 - gamma w) ^ m := by
  let s := simplex m
  have h : (s ×ˢ s) ∩ ((fun y : E m × E m => (v,w) + y) '' (s ×ˢ s)) =
      (s ∩ ((fun y : E m => v + y) '' s)) ×ˢ (s ∩ ((fun y : E m => w + y) '' s)) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨hx,hy⟩, ⟨⟨z,k⟩, ⟨hz,hk⟩, h⟩⟩
      exact ⟨⟨hx, z,hz, congrArg Prod.fst h⟩, ⟨hy,k,hk,congrArg Prod.snd h⟩⟩
    · rintro ⟨⟨hx,z,hz,hzx⟩, ⟨hy,k,hk,hky⟩⟩
      exact ⟨⟨hx,hy⟩, (z,k), ⟨hz,hk⟩, Prod.ext hzx hky⟩
  change (volume ((s ×ˢ s) ∩ _)).toReal = _
  rw [h]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  change bodyVolume (simplex m ∩ _) * bodyVolume (simplex m ∩ _) = _
  rw [simplex_overlap_volume v hv, simplex_overlap_volume w hw]
  ring
```

The following extrusion block compiled independently in turn 4.

```lean
open scoped ENNReal

def verticalSweep {m : ℕ} (K : Set (E m × ℝ)) (t : ℝ) : Set (E m × ℝ) :=
  (fun p : (E m × ℝ) × ℝ => (p.1.1, p.1.2 + p.2)) '' (K ×ˢ Icc 0 t)

theorem mem_verticalSweep {m : ℕ} {K : Set (E m × ℝ)} {t y : ℝ} {x : E m} :
    (x,y) ∈ verticalSweep K t ↔ ∃ z, (x,z) ∈ K ∧ ∃ s ∈ Icc 0 t, z + s = y := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,r⟩, ⟨hab,hr⟩, h⟩
    have e : (a, b+r) = (x,y) := h
    cases e
    exact ⟨b,hab,r,hr,rfl⟩
  · rintro ⟨z,hz,s,hs,rfl⟩
    exact ⟨((x,z),s), ⟨hz,hs⟩, rfl⟩

theorem verticalFiber_Icc {m : ℕ} {K : Set (E m × ℝ)}
    (hk : IsCompact K) (hc : Convex ℝ K) {x : E m} (hx : x ∈ Prod.fst '' K) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.mk x ⁻¹' K = Icc a b := by
  let F := Prod.mk x ⁻¹' K
  have hn : F.Nonempty := by
    obtain ⟨⟨u,y⟩, hy, rfl⟩ := hx
    exact ⟨y,hy⟩
  have hf : IsCompact F := (hk.image continuous_snd).of_isClosed_subset
    (hk.isClosed.preimage (continuous_const.prodMk continuous_id))
    (fun y hy => ⟨(x,y),hy,rfl⟩)
  obtain ⟨a,ha,hmin⟩ := hf.exists_isLeast hn
  obtain ⟨b,hb,hmax⟩ := hf.exists_isGreatest hn
  have cf : Convex ℝ F := by
    intro p hp q hq c d h₁ h₂ h₃
    have h := hc (show (x,p) ∈ K from hp) (show (x,q) ∈ K from hq) h₁ h₂ h₃
    change (c • x + d • x, c • p + d • q) ∈ K at h
    change (x, c • p + d • q) ∈ K
    simpa only [← add_smul, h₃, one_smul] using h
  exact ⟨a,b,hmin hb, Set.Subset.antisymm (fun y hy => ⟨hmin hy,hmax hy⟩)
    (cf.ordConnected.out ha hb)⟩

theorem verticalSweep_fiber {m : ℕ} {K : Set (E m × ℝ)} {x : E m} {a b t : ℝ}
    (ht : 0 ≤ t) (hab : a ≤ b) (hf : Prod.mk x ⁻¹' K = Icc a b) :
    Prod.mk x ⁻¹' verticalSweep K t = Icc a (b+t) := by
  have hz (z : ℝ) : (x,z) ∈ K ↔ a ≤ z ∧ z ≤ b := Set.ext_iff.mp hf z
  ext y
  change (x,y) ∈ verticalSweep K t ↔ a ≤ y ∧ y ≤ b+t
  rw [mem_verticalSweep]
  constructor
  · rintro ⟨z,h,s,⟨hs,hs'⟩,rfl⟩
    obtain ⟨ha,hb⟩ := (hz z).mp h
    exact ⟨by linarith, add_le_add hb hs'⟩
  · rintro ⟨ha,hy⟩
    by_cases h : y ≤ b
    · exact ⟨y,(hz _).mpr ⟨ha,h⟩,0,⟨le_rfl,ht⟩,add_zero _⟩
    · exact ⟨b,(hz _).mpr ⟨hab,le_rfl⟩,y-b,⟨by linarith,by linarith⟩,by ring⟩

theorem volume_verticalSweep {m : ℕ} {K : Set (E m × ℝ)}
    (hk : IsCompact K) (hc : Convex ℝ K) {t : ℝ} (ht : 0 ≤ t) :
    volume (verticalSweep K t) = ENNReal.ofReal t * volume (Prod.fst '' K) + volume K := by
  classical
  let A := Prod.fst '' K
  have hA : MeasurableSet A := (hk.image continuous_fst).measurableSet
  have hS : IsCompact (verticalSweep K t) :=
    (hk.prod isCompact_Icc).image
      (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))
  let g : E m → ℝ≥0∞ := A.indicator (fun _ => ENNReal.ofReal t)
  have hg : Measurable g := measurable_const.indicator hA
  have hsec (x : E m) : volume (Prod.mk x ⁻¹' verticalSweep K t) =
      g x + volume (Prod.mk x ⁻¹' K) := by
    by_cases hx : x ∈ A
    · obtain ⟨a,b,hab,hf⟩ := verticalFiber_Icc hk hc hx
      rw [verticalSweep_fiber ht hab hf, hf, Real.volume_Icc, Real.volume_Icc]
      simp only [g, Set.indicator_of_mem hx]
      rw [show b+t-a = t+(b-a) by ring, ENNReal.ofReal_add ht (sub_nonneg.mpr hab)]
    · have h₀ : Prod.mk x ⁻¹' K = ∅ := by
        ext y
        exact iff_false_intro (fun h => hx ⟨(x,y),h,rfl⟩)
      have h₁ : Prod.mk x ⁻¹' verticalSweep K t = ∅ := by
        ext y
        apply iff_false_intro
        intro h
        obtain ⟨z,hz,_⟩ := mem_verticalSweep.mp h
        exact hx ⟨(x,z),hz,rfl⟩
      simp [g, hx, h₀, h₁]
  change (volume.prod volume) (verticalSweep K t) =
    ENNReal.ofReal t * volume A + (volume.prod volume) K
  rw [Measure.prod_apply hS.measurableSet, Measure.prod_apply hk.measurableSet]
  simp_rw [hsec]
  rw [lintegral_add_left hg]
  simp [g, lintegral_indicator hA]
```

In turn 5, the declarations from `exists_perp_frame` through `exists_projectionVolume_frame` elaborated before the later errors. Here is that part with unused search alternatives omitted and the two compiler-suggested proof terms made explicit:

```lean
theorem exists_perp_frame {d : ℕ} {u : E d} (hu : ‖u‖ = 1) :
    Nonempty (E (d - 1) ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) := by
  let H := (ℝ ∙ u)ᗮ
  have hne : u ≠ 0 := by
    rintro rfl
    simpa using hu
  have hline : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hne
  have htotal : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ H =
      Module.finrank ℝ (E d) := by
    change Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ (ℝ ∙ u)ᗮ = _
    exact (ℝ ∙ u).finrank_add_finrank_orthogonal
  have hd : Module.finrank ℝ (E d) = d := by simp [E]
  have hdim : Module.finrank ℝ H = d - 1 := by omega
  have e : H ≃ₗᵢ[ℝ] E (d - 1) := by
    rw [← hdim]
    exact (stdOrthonormalBasis ℝ H).repr
  exact ⟨e.symm⟩

theorem normalized_isometry_image {m d : ℕ} (f : E m → E d)
    (hf : Isometry f) (s : Set (E m)) :
    Measure.euclideanHausdorffMeasure m (f '' s) =
      Measure.euclideanHausdorffMeasure m s := by
  exact Isometry.euclideanHausdorffMeasure_image hf s

theorem normalized_full_dimension (m : ℕ) :
    (Measure.euclideanHausdorffMeasure m : Measure (E m)) = volume := by
  exact EuclideanSpace.euclideanHausdorffMeasure_eq_volume m

theorem projectionVolume_in_frame {d : ℕ} (u : E d) (K : Set (E d))
    (f : E (d - 1) → E d) (hf : Isometry f) (hr : project u '' K ⊆ range f) :
    projectionVolume K u = (volume (f ⁻¹' (project u '' K))).toReal := by
  have he : f '' (f ⁻¹' (project u '' K)) = project u '' K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hr hx
      exact ⟨y, hx, rfl⟩
  unfold projectionVolume
  apply congrArg ENNReal.toReal
  calc
    _ = Measure.euclideanHausdorffMeasure (d - 1) (f '' (f ⁻¹' (project u '' K))) :=
      congrArg (fun s : Set (E d) => Measure.euclideanHausdorffMeasure (d - 1) s) he.symm
    _ = _ := by rw [normalized_isometry_image f hf, normalized_full_dimension]

theorem exists_projectionVolume_frame {d : ℕ} {u : E d} (hu : ‖u‖ = 1) :
    ∃ e : E (d - 1) ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ, ∀ K : Set (E d),
      projectionVolume K u =
        (volume ((fun z => (e z : E d)) ⁻¹' (project u '' K))).toReal := by
  obtain ⟨e⟩ := exists_perp_frame hu
  refine ⟨e, fun K => ?_⟩
  have hi : Isometry ((↑) : (ℝ ∙ u)ᗮ → E d) := fun _ _ => rfl
  apply projectionVolume_in_frame u K _ (hi.comp e.isometry)
  rintro _ ⟨y, hy, rfl⟩
  have hmem : project u y ∈ (ℝ ∙ u)ᗮ := by
    change (ℝ ∙ u)ᗮ.starProjection y ∈ (ℝ ∙ u)ᗮ
    exact ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto y).property
  exact ⟨e.symm ⟨project u y, hmem⟩, by simp⟩
```

**What remains unverified.** Turn 5’s `product_overlap_loss_derivative` did not compile: `simp` made no progress on some conversion goals, and the displayed scalar goal was the distributive identity \(mV^2(a+b)=V^2(mb)+V^2(ma)\). The trailing `#find` queries also timed out. More importantly, the frame result identifies the **base** measure but does not yet show that \((z,s)\mapsto e(z)+su\) carries **product volume** to ambient volume and transports `verticalSweep` to \(S_t\). The ordinary Lean product has the max norm, so this map should not be asserted to be a linear isometry from that product. After this transport, the directional bounds, the volume of \(Q_m\), the simplex factorial volume, and the final witness comparison still need Lean proofs. The overlap line succeeds mathematically, but neither answer theorem has been compiled or axiom-checked.
