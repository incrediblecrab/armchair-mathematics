REPORT:

Neither `answer_P` nor `answer_notP` is proved. The shared-shift method does establish the **sharp bound at mesh \(1/8\)** for the parity-vertex regular tetrahedron and all nine specified directions simultaneously. No limiting argument is needed. In fact, if \(E\) is the total base area in the six edge directions and \(C\) the total in the three coordinate directions, the result is
\[
E+\frac{140}{99\sqrt2}C\ \ge\ \sqrt2=\frac12 A_{\min}(K).
\]
Since \(140^2<2\cdot99^2\), equality in the ordinary area bound requires \(C=0\). This is an exact-computation and mathematical result for the restricted problem, not an end-to-end Lean proof.

**The finite certificates.** Let \(V\) have rows \((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)\). Then \(K=\{x:Vx\ge-\mathbf1\}\). Set \(\delta=1/8\), and use one shift \(s\) uniform on \([0,1)^3\). Writing \(h_i=\lfloor (Vs)_i\rfloor\), the shifted sites in \(K\) are exactly
\[
\{\delta(k+s): k\in\mathbb Z^3,\ Vk+8\mathbf1+h\ge0\}.
\]
Thus the incidence matrix is constant on each offset type. Its rows are retained \(k\); its column label for the line through \(k\) in primitive direction \(d\) is \((d,k\times d)\), using one orientation per direction.

Almost surely \(h_0\in\{0,1,2\}\), the other entries lie in \(\{-2,-1,0\}\), and \(\sum h_i\in\{-3,-2,-1\}\): the four fractional parts lie strictly between zero and one and \(\sum(Vs)_i=0\). Turn 5 enumerated all tuples in these ranges. Up to tetrahedral symmetry and integer translation there are four types. The classification test is exact: all facet permutations are induced by signed coordinate permutations preserving the nine directions. After such a permutation, two offsets of equal sum differ by \(Vz\) for integral \(z\) exactly when \(V^\mathsf T(h-h')\equiv0\bmod4\), since \(V^\mathsf TV=4I\) and \(VV^\mathsf T=4I-\mathbf1\mathbf1^\mathsf T\).

Here are the integer certificate checks. In each row, \(Q=10^6\), the nonnegative integer site weights sum to \(S\), and their sum on **every** edge line is at most \(qQ\), on **every** coordinate line at most \(pQ\).

| Offset \(h\) | Sites | Lines | \(T\) | \(p/q\) | \(S\) |
|---|---:|---:|---:|---:|---:|
| \((0,-1,-1,-1)\) | 1240 | 2025 | 120 | 140/99 | 11879999691 |
| \((0,-1,-1,0)\) | 1360 | 2145 | 128 | 7/5 | 639120885 |
| \((1,-1,-1,-1)\) | 1376 | 2214 | 128 | 140/99 | 12671999680 |
| \((1,-1,-1,0)\) | 1496 | 2304 | 136 | 140/99 | 13463999668 |
| \((0,-2,-2,-2)\), fixed inner cubes | 924 | 1686 | 98 | 140/99 | 9701999780 |

Turn 5 gives the reproducible certificate generator and checker. The floating-point LP was used only to *find* weights: the code rounded them to integers, checked nonnegativity and all incidence-matrix column inequalities by integer arithmetic, and computed the displayed integer sums. Enumerating \(k\in[-11,11]^3\) loses no sites: the listed inequalities imply \(Vk\ge-9\mathbf1\), hence \(k\in9K\subseteq[-9,9]^3\).

For a cover using \(a\) edge lines and \(b\) coordinate lines, counting each covered site's weight at least once gives \(Q(qa+pb)\ge S\). In the \(140/99\) rows integrality gives \(99a+140b\ge99T\) directly. In the \(7/5\) row it gives \(5a+7b\ge640\), which also implies \(99a+140b\ge99\cdot128\). For the fixed inner cubes the optimum in edge-line cost units is exactly \(98\): use direction \((0,1,1)\) at integer first coordinate \(j=0,\ldots,6\), with \(|k_y-k_z|\le6-j\), and \((0,1,-1)\) at \(j=-7,\ldots,-1\), with \(-8-j\le k_y+k_z\le6+j\). These use \(49\) lines each. The fixed-inner result alone gives only \(49\sqrt2/64\) in physical area.

**Why the shifted result reaches \(\sqrt2\).** For primitive \(d\), complete \(d\) to a unimodular integer basis \(v,w,d\). The projected lattice in \(d^\perp\) has basis \(\delta\pi_d v,\delta\pi_d w\) and covolume
\[
c_d=\delta^2|\det(v,w,d)|/\|d\|=\delta^2/\|d\|,
\]
where \(\pi_d\) denotes orthogonal projection perpendicular to \(d\). For any measurable base \(B\), the number of projected sites in \(B\) is a nonnegative lattice-periodic function of \(s\). Its integral over the unit cube equals its integral over the unimodular basis parallelepiped, since both tile by \(\mathbb Z^3\). In the latter coordinates the \(d\)-coordinate drops out and the other two coordinates are uniform on the projected fundamental parallelogram. Summing the indicator of \(B\) over its lattice translates and integrating therefore gives expectation \(\operatorname{area}(B)/c_d\). This computes each marginal using the **same** shift; no inter-direction independence is assumed.

At each shift take the lines through retained sites whose projected points belong to covering bases. They hit all retained sites. Their counts satisfy \(\mathbb E a\le\sqrt2 E/\delta^2\) and \(\mathbb E b\le C/\delta^2\); discarding unused lines or duplicates can only decrease the counts. In all four shifted rows the threshold is
\[
T(h)=128+8\bigl(\textstyle\sum_i h_i+2\bigr).
\]
Each \((Vs)_i\bmod 1\) is uniform on \([0,1)\), by conditioning on two shift coordinates and using the coefficient \(\pm1\) of the third. Consequently \(\mathbb E\sum h_i=-2\) and \(\mathbb E T=128\). Averaging \(a+(140/99)b\ge T\) and multiplying by \(\delta^2/\sqrt2\) gives the claimed inequality.

For the normalization, each face has area \(2\sqrt3\) and unit normal \(\pm V_i/\sqrt3\). The shadow area is half the sum of absolute projected facet areas, since almost every shadow point is counted on the front and back faces. It is therefore \(\sum_i|V_i\cdot u|\). The four entries of \(Vu\) sum to zero and their squares sum to \(4\) for unit \(u\). If their positive sum is \(t\), the square sum is at most \(2t^2\), giving shadow area \(2t\ge2\sqrt2\), attained at \(u=(0,1,1)/\sqrt2\). The cover bound is attained as well: at first coordinate \(x\), the tetrahedron obeys \(|y+z|\le1+x\), \(|y-z|\le1-x\). Cover \(x\ge0\) along \((0,1,1)\) and \(x\le0\) along \((0,1,-1)\). Each triangular base has area \(\int_0^1\sqrt2(1-x)\,dx=1/\sqrt2\).

**Lean status.** The following three lemmas compiled in Turn 7. They establish the finite packing implication, the periodized-count integral given a measure-preserving shift, and the integer rounding step. The concrete incidence certificates and projected-shift instantiation were not formalized.

```lean
open scoped ENNReal

theorem latticeShift_fractional_packing
    {X L : Type*} [Fintype X] [Fintype L] [DecidableEq L]
    (hits : X → L → Prop) [DecidableRel hits]
    (selected : Finset L) (weight : X → ℕ) (cap : L → ℕ)
    (hcover : ∀ x, ∃ l ∈ selected, hits x l)
    (hcap : ∀ l ∈ selected, ∑ x : X, (if hits x l then weight x else 0) ≤ cap l) :
    ∑ x : X, weight x ≤ ∑ l ∈ selected, cap l := by
  calc
    _ ≤ ∑ x : X, ∑ l ∈ selected, (if hits x l then weight x else 0) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨l, hl, hh⟩ := hcover x
      calc
        weight x = (if hits x l then weight x else 0) := (if_pos hh).symm
        _ ≤ _ := Finset.single_le_sum (f := fun l => if hits x l then weight x else 0)
          (fun _ _ => Nat.zero_le _) hl
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hcap

theorem latticeShift_periodized_count
    {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddGroup G] [Countable G] [AddAction G Y] [MeasurableConstVAdd G Y]
    {ν : Measure X} {μ : Measure Y} [VAddInvariantMeasure G Y μ]
    {F B : Set Y} (hF : IsAddFundamentalDomain G F μ) (hB : MeasurableSet B)
    {shift : X → Y} (hshift : MeasurePreserving shift ν (μ.restrict F)) :
    (∫⁻ x, ∑' g : G, B.indicator (fun _ => (1 : ℝ≥0∞)) (-g +ᵥ shift x) ∂ν) = μ B := by
  let f : Y → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB
  have hm (g : G) : Measurable (fun y : Y => f (-g +ᵥ y)) := by
    apply hf.comp
    first | exact measurable_const_vadd (-g) | fun_prop
  have hsum : Measurable (fun y : Y => ∑' g : G, f (-g +ᵥ y)) := by
    first | exact Measurable.ennreal_tsum hm | exact Measurable.tsum hm | fun_prop
  calc
    _ = ∫⁻ y in F, ∑' g : G, f (-g +ᵥ y) ∂μ := hshift.lintegral_comp hsum
    _ = ∑' g : G, ∫⁻ y in F, f (-g +ᵥ y) ∂μ :=
      lintegral_tsum (fun g => (hm g).aemeasurable)
    _ = ∫⁻ y, f y ∂μ := (hF.lintegral_eq_tsum' f).symm
    _ = μ B := by simp [f, lintegral_indicator hB]

theorem latticeShift_n8_integer_cut (a b T : ℕ)
    (h : (T = 120 ∧ 11879999691 ≤ (99*a + 140*b)*1000000) ∨
         (T = 128 ∧ 639120885 ≤ (5*a + 7*b)*1000000) ∨
         (T = 128 ∧ 12671999680 ≤ (99*a + 140*b)*1000000) ∨
         (T = 136 ∧ 13463999668 ≤ (99*a + 140*b)*1000000) ∨
         (T = 98 ∧ 9701999780 ≤ (99*a + 140*b)*1000000)) :
    (T : ℝ) ≤ (a : ℝ) + Real.sqrt 2 * (b : ℝ) := by
  have hc : 99*T ≤ 99*a + 140*b := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> omega
  have hr : 99*(T : ℝ) ≤ 99*(a : ℝ) + 140*(b : ℝ) := by exact_mod_cast hc
  have hs : (140 / 99 : ℝ) ≤ Real.sqrt 2 := by
    first
    | exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    | by_contra! hh
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg 2) hh
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : (0 : ℝ) ≤ b := by positivity
  linarith only [hr, mul_le_mul_of_nonneg_right hs hb]
```

The decisive limitation is the direction set, not the mesh: an additional rational axis introduces columns whose weight caps were never checked, and an irrational axis need not have a projected lattice at all. The certificate therefore does not decide the unrestricted question even for this tetrahedron.
