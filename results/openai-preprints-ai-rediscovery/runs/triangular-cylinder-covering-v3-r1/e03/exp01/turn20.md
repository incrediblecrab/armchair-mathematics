REPORT:

Neither `answer_P` nor `answer_notP` was proved. The strongest computational result is an **exclusion over all invertible affine deformations**, not just the trial metrics: no integral selection from the following simplex tile menus gives a strict counterexample.

| Mesh parameter \(n\) | Axis menu excluded |
|---|---|
| \(4,6\) | Six edges, three opposite-edge-midpoint axes, twelve face medians, four vertex altitudes |
| \(8,10,12\) | Six edges and three opposite-edge-midpoint axes |

The regular tetrahedron attains equality in these menus. The exclusions use integer-checked LP certificates, not Lean. There is also a mesh-independent geometric exclusion: **four crossing edge axes and any one additional axis cannot give a counterexample on any tetrahedron**, even with arbitrary Borel bases.

### What the computation certifies

Write \(p_0,\ldots,p_3\) for the vertices, \(J=|\det(p_1-p_0,p_2-p_0,p_3-p_0)|\), and normalize the diameter to one. The target cost is \(J/4\). Indeed, for a unit physical velocity with barycentric velocities \(v_i\), the shadow has area \((J/2)\sum_i(v_i)_+\), by summing the projected areas of its forward-facing facets. The physical velocity is \(\sum_i v_i p_i\). Dividing its positive and negative parts by their common mass \(S=\sum_i(v_i)_+\) expresses it as \(S\) times the difference of two points of the tetrahedron. Thus \(S\ge1\), with equality along a longest edge.

The meshes use \(X_i=n\lambda_i\). For an edge \(ij\), use quotient coordinates \(X_k,X_l\) from the complementary indices. In each unit square, cut by equality of the two fractional parts and by their sum at \(1/2,1,3/2\). For a midpoint axis \(ij\mid kl\), use \(X_i-X_j,X_k-X_l\) and cut each unit square by its two diagonals. The additional median tiles use unit rectangles in \(X_d,X_b-X_c\) for velocity proportional to \((-2,1,1,0)\) in indices \(a,b,c,d\). Altitude tiles use unit squares split at fractional-part sum one in \(X_b-X_c,X_c-X_d\). Tiles are clipped to the actual shadow.

Here is why the LP checks exclude **integral**, possibly asymmetric selections.

1. For each interior test point, its incidence row requires the sum of its selected tile indicators to be at least one. Only necessary rows are needed for an exclusion. The test points in the successful checks have integer numerators, and their tile labels were computed by integer division and comparisons.
2. In units of \(J/(4\cdot12n^2)\), a tile costs \(w/\ell\), where \(w\) is an integer and \(\ell\) is its transformed axis length, using a velocity from one simplex point to another. For example, an edge tile has \(w=3\) or \(9\); a midpoint tile has \(w=3\). A metric box supplies an integer \(q\le128/\ell\) for each axis class. The surrogate price of an individual tile is \(wq\).
3. Put \(T=128\cdot12n^2\). For each successful box, the solver's dual was rounded down to nonnegative integers \(y\) with common denominator \(Y\). The checks were \(A^\mathsf{T}y\le Y\,\mathrm{price}\) and \(\sum y>(T-1)Y\), both in integer arithmetic. Consequently every cover has surrogate price \(>T-1\). Before symmetry averaging that price is an integer, so it is at least \(T\). When symmetry was used, averaging an arbitrary selection over the box's symmetry group preserves its surrogate price and gives feasible fractional orbit variables; there is no assumption that the selection itself is symmetric.
4. For the 25-axis check, any metric can be enlarged until its unit edges contain a spanning tree. If their span is deficient, add \(t vv^\mathsf{T}\) to the metric with \(v\ne0\) annihilating the span. Old unit lengths stay fixed; some other edge length increases because the edges span. Stop at the first new unit edge. The rank strictly increases, and no tile gets more expensive. A spanning tree on four vertices is a star or a path. Turn 7 exhausted the boxes for both at \(n=4,6\).
5. For nine axes there is a smaller envelope. Distinguish the matching with longest midpoint axis. Write \(x,y\) for its edge lengths squared and \(U,V\) for the sums of squared edge lengths in the other matchings. The three squared midpoint lengths are
   \[
   (U+V-x-y)/4,\quad(x+y+U-V)/4,\quad(x+y+V-U)/4.
   \]
   All nine lengths are dominated by setting the four crossing edges to length one and the distinguished squared edge lengths to \(a,b\le1\). If the longest midpoint length squared is at most \(1/2\), take \(a=b=1\). Otherwise choose \(a\ge x,b\ge y\) with \(a+b=4-(U+V-x-y)\); this sum lies between \(x+y\) and \(2\). The new squared midpoint lengths are \(1-(a+b)/4,(a+b)/4,(a+b)/4\); domination of the latter two follows from \(U,V\le2\). The envelope is realizable by taking the two half-edges and their midpoint displacement mutually perpendicular.

For reproducibility, after ordering \(a\le b\), the successful five-component price multipliers in turn 13 were as follows. The component order is distinguished edge \(a\), distinguished edge \(b\), crossing edges, distinguished midpoint, other midpoints.

| Mesh | Box | Certified \(q\) |
|---|---|---|
| 8 | \(a\le1/2\) | \(181,128,128,128,209\) |
| 8, 10, 12 | \(a\ge1/2\) | \(128,128,128,147,181\) |
| 10, 12 | \(b\le1/2\) | \(181,181,128,128,256\) |
| 10, 12 | \(a\le1/2\le b\) | \(181,128,128,136,209\) |

Independent axis-length relaxations did give deficits, but not in a single affine geometry. The apparent regular-metric deficit in turn 8 was a pricing error: the midpoint price lacked a factor \(\sqrt2\). With determinant-based prices in turn 9 the sampled regular LP returned one. The enriched ten-family search did not exhaust its metric boxes.

### A mesh-independent exclusion

Split the vertices into two opposite edges. Let \(u,v\) be their physical half-edge vectors and \(c\) the displacement from the second midpoint to the first. Use coordinates
\[
t=\lambda_0+\lambda_1,\qquad x=\lambda_0-\lambda_1,\qquad y=\lambda_2-\lambda_3.
\]
The tetrahedron is \(0\le t\le1,\ |x|\le t,\ |y|\le1-t\). Its physical parametrization has linear part \((c,u,v)\) and absolute determinant \(J/4\).

Consider the three sections \(t=1/2,\ x=0,\ y=0\). Each has **coordinate area one** in its two free coordinates: the first is a unit square, and the other areas are \(\int_0^1 2(1-t)\,dt\) and \(\int_0^1 2t\,dt\). For velocity \(w=s c+a u+b v\), projection of a section normal to coordinate \(j\) onto \(w^\perp\) has constant area Jacobian
\[
\frac J4\,\frac{|(s,a,b)_j|}{\|w\|}.
\]
This follows by taking the scalar triple product of the two physical section tangents with \(w/\|w\|\).

Let \(D_*\) be the longest of the four crossing edges. The eight signed cube corners \(\pm c\pm u\pm v\) are those edges and their negatives. Convexity of the norm on the cube gives
\[
\|s c+a u+b v\|\le D_*\max(|s|,|a|,|b|).
\]
Choose the section corresponding to a largest component of the **one additional velocity**. Its Jacobian is at least \(J/(4D_*)\). The same section works for all four crossing edges: each has every coordinate component of absolute value one. On that section the part covered by each cylinder projects into its base, so its base area is at least \(J/(4D_*)\) times the coordinate area of the part it covers. Summing over the cover gives at least \(J/(4D_*)\ge J/(4D)\), where \(D\) is the tetrahedron diameter. This argument allows repeated axes and does not require the bases to be tiles.

A second exclusion applies to finite transverse tile covers that are sharp in the collapsed \(t\)-metric. Normalize their velocities to \((1,a_i,b_i)\). Their traces at \(t=1/2\) have areas \(w_i\); assume \(\sum_i w_i=1\). Since they cover the unit middle square, they partition it up to null sets. Put \(s=2t-1\) and use the physical position vector doubled about the middle center:
\[
Z=s c+2x u+2y v.
\]
Each trace translates, so its \(Z\)-velocity in \(s\) is \(c+a_i u+b_i v\). The sum of its second moments over all traces is a quadratic in \(s\) with quadratic coefficient \(\sum_i w_i\|c+a_i u+b_i v\|^2\). The section rectangle has coordinate area \(1-s^2\), hence the excess multiplicity of the traces, counting also their parts outside the rectangle, has mass exactly \(s^2\). On that excess, \(\|Z\|^2\le B+o(1)\), where \(B=\max\|u\pm v\|^2\): at zero the traces lie almost everywhere in the unit square, and there are only finitely many translation velocities.

The rectangle's own second moment is
\[
(1-s^2)\left(s^2\|c\|^2+(1+s)^2\|2u\|^2/12+(1-s)^2\|2v\|^2/12\right).
\]
Comparing at \(s\) and \(-s\) cancels the linear term and gives
\[
\sum_i w_i\|c+a_i u+b_i v\|^2\le\|c\|^2+B\le D_*^2.
\]
The last step is the parallelogram identity applied to \(c\pm(u+v)\) and \(c\pm(u-v)\). For \(l_i=\|c+a_i u+b_i v\|/D_*\), the inequality \(1/l_i\ge(3-l_i^2)/2\) now gives \(\sum_i w_i/l_i\ge1\). By the section Jacobian this is precisely a cost lower bound of \(J/(4D_*)\). This does **not** exclude covers with excess middle area.

### Where the continuous density attempt fails

In the same coordinates, on \(0<t<1/2\) put two disks of radius \(t\) at \((0,\pm(1-2t))\), each with density \(1/(\pi\sqrt{t^2-r^2})\) inside the disk and zero outside. On the other half exchange \(x,y\) and replace \(t\) by \(1-t\). Both disks fit because the center displacement plus radius is \(1-t\). Each disk has mass \(2t\), by radial integration, so the total mass in the tetrahedron is one.

An in-plane velocity \((0,a,b)\) has fiber load at most \(2/\sqrt{a^2+b^2}\), by the elementary inverse-square-root chord integral. The transverse velocity \((1,0,0)\) has load at most \(2/\sqrt3\). Indeed, with \(h=|t-1/2|\) and \(H=1/4-x^2-y^2\), the four radicands are \(H-dh-3h^2\), with \(d=1\pm4y,1\pm4x\). For \(H>0\), integrating on the positive half-line gives angle \(\pi/2-\arctan(d/(2\sqrt{3H}))\), divided by \(\pi\sqrt3\). In each pair the two \(d\)'s sum to \(2\), so their angles sum to at most \(\pi\) by oddness and monotonicity of arctangent. For \(H\le0\), at most one member of each pair contributes, and its angle is at most \(\pi\). At \(x=y=9/25\) the bound is sharp: each contributing quadratic has both roots \((11\pm2\sqrt{13})/150\) in \((0,1/2)\).

This density **fails even for a crossing edge of the regular tetrahedron**. Take velocity \((1,1,1)\) through \(x=3/10,\ y=-3/10\) at the middle. One disk on each half gives the same radicand
\[
7/100+h/5-h^2=2/25-(h-1/10)^2.
\]
Its positive root is below \(1/2\), and integration from zero to that root gives strictly more than \(\pi/2\) before the \(1/\pi\) normalization. These two contributions alone give load greater than one, as they do on nearby lines by continuity. The allowed load for this diameter-length edge is one: physical volume has coordinate Jacobian \(J/4\), and physical arclength per unit fiber parameter is \(D\). Thus the failure is on a positive-area set of fibers, not just an exceptional line. Turn 19's Lean block did not compile as a whole; its final arithmetic rewrite left `1 + 1 = 2`.

### Compiled Lean lemmas

These are the successful algebraic parts from turns 11 and 17. They do not formalize the geometric section Jacobian, the LP checks, or an answer theorem.

```lean
noncomputable def tileSweep_rectMoment (c e f s : ℝ) : ℝ :=
  (1 - s^2) * (s^2*c + (1+s)^2*e/12 + (1-s)^2*f/12)

theorem tileSweep_second_coefficient {c e f B velocity linear : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
      ∀ s ∈ ({t, -t} : Set ℝ),
        (e+f)/12 + s*linear + s^2*velocity ≤
          tileSweep_rectMoment c e f s + (B+ε)*s^2) :
    velocity ≤ c+B := by
  by_contra! hbad
  let ε := (velocity - (c+B))/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨t, ht, hboth⟩ := h ε hε
  have hp := hboth t (by simp)
  have hn := hboth (-t) (by simp)
  have hfour : 0 ≤ t^4 * (c + (e+f)/12) := by positivity
  have hstrict : 0 < t^2 * (velocity - (c+B+ε)) := by
    apply mul_pos (by positivity)
    dsimp [ε]
    linarith
  unfold tileSweep_rectMoment at hp hn
  nlinarith only [hp, hn, hfour, hstrict]

theorem tileSweep_effective_diameter (c u v : Space) :
    ‖c‖^2 + max (‖u+v‖^2) (‖u-v‖^2) =
      max ((‖c+(u+v)‖^2 + ‖c-(u+v)‖^2)/2)
          ((‖c+(u-v)‖^2 + ‖c-(u-v)‖^2)/2) := by
  have hp (d : Space) : (‖c+d‖^2 + ‖c-d‖^2)/2 = ‖c‖^2 + ‖d‖^2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [hp, hp, add_max]

theorem tileSweep_diameter_moment (c u v : Space) (D : ℝ)
    (h : ∀ d ∈ ({u+v, u-v} : Set Space), ‖c+d‖ ≤ D ∧ ‖c-d‖ ≤ D) :
    ‖c‖^2 + max (‖u+v‖^2) (‖u-v‖^2) ≤ D^2 := by
  have hp (d : Space) (hd : d ∈ ({u+v, u-v} : Set Space)) :
      ‖c‖^2 + ‖d‖^2 ≤ D^2 := by
    obtain ⟨h₁,h₂⟩ := h d hd
    have H₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have H₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    rw [norm_add_sq_real] at H₁
    rw [norm_sub_sq_real] at H₂
    linarith
  rcases le_total (‖u+v‖^2) (‖u-v‖^2) with H | H
  · rw [max_eq_right H]
    exact hp _ (by simp)
  · rw [max_eq_left H]
    exact hp _ (by simp)

theorem tileSweep_cost_of_second_moment {m : ℕ} (w l : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 < l i) (hs : ∑ i, w i = 1)
    (hm : ∑ i, w i * (l i)^2 ≤ 1) :
    1 ≤ ∑ i, w i / l i := by
  have hi (i : Fin m) : (3*w i - w i*(l i)^2)/2 ≤ w i / l i := by
    apply (le_div_iff₀ (hl i)).2
    have hpos : 0 ≤ l i + 2 := by linarith [hl i]
    nlinarith only [mul_nonneg (hw i) (mul_nonneg (sq_nonneg (l i-1)) hpos)]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hs] at H
  linarith only [H, hm]

theorem tileMetric_nine_axis_envelope (x y U V : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hU : U ≤ 2) (hV : V ≤ 2)
    (h₁ : x+y+U-V ≤ U+V-x-y) (h₂ : x+y+V-U ≤ U+V-x-y) :
    ∃ a b : ℝ, x ≤ a ∧ a ≤ 1 ∧ y ≤ b ∧ b ≤ 1 ∧
      (U+V-x-y)/4 ≤ 1-(a+b)/4 ∧
      (x+y+U-V)/4 ≤ (a+b)/4 ∧ (x+y+V-U)/4 ≤ (a+b)/4 := by
  by_cases h : U+V-x-y ≤ 2
  · exact ⟨1, 1, hx', le_rfl, hy', le_rfl, by linarith, by linarith, by linarith⟩
  · let S := 4-(U+V-x-y)
    have hS : x+y ≤ S := by dsimp [S]; linarith
    have hS' : S ≤ 2 := by dsimp [S]; linarith
    by_cases H : S-y ≤ 1
    · refine ⟨S-y, y, by linarith, H, le_rfl, hy', ?_, ?_, ?_⟩ <;>
        dsimp [S] <;> linarith
    · refine ⟨1, S-1, hx', le_rfl, by linarith, by linarith, ?_, ?_, ?_⟩ <;>
        dsimp [S] <;> linarith

private theorem tileSweep_segment_bound (z x : Space) (r D : ℝ)
    (hr : |r| ≤ 1) (hp : ‖z + x‖ ≤ D) (hm : ‖z - x‖ ≤ D) :
    ‖z + r • x‖ ≤ D := by
  obtain ⟨hl, hh⟩ := abs_le.mp hr
  have ha : 0 ≤ (1+r)/2 := by linarith
  have hb : 0 ≤ (1-r)/2 := by linarith
  calc
    ‖z + r • x‖ =
        ‖((1+r)/2) • (z+x) + ((1-r)/2) • (z-x)‖ := by
          congr 1
          module
    _ ≤ ‖((1+r)/2) • (z+x)‖ + ‖((1-r)/2) • (z-x)‖ := norm_add_le _ _
    _ = ((1+r)/2)*‖z+x‖ + ((1-r)/2)*‖z-x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ ((1+r)/2)*D + ((1-r)/2)*D :=
          add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hm hb)
    _ = D := by ring

theorem tileSweep_cube_bound (c u v : Space) (D s a b : ℝ)
    (h : ∀ i ∈ ({1,-1} : Set ℝ), ∀ j ∈ ({1,-1} : Set ℝ),
      ∀ k ∈ ({1,-1} : Set ℝ), ‖i • c + j • u + k • v‖ ≤ D)
    (hs : |s| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖s • c + a • u + b • v‖ ≤ D := by
  have H (i : ℝ) (hi : i ∈ ({1,-1} : Set ℝ)) (j : ℝ)
      (hj : j ∈ ({1,-1} : Set ℝ)) : ‖i • c + j • u + b • v‖ ≤ D := by
    apply tileSweep_segment_bound _ _ _ _ hb
    · simpa using h i hi j hj 1 (by simp)
    · simpa [sub_eq_add_neg] using h i hi j hj (-1) (by simp)
  have J (i : ℝ) (hi : i ∈ ({1,-1} : Set ℝ)) :
      ‖i • c + a • u + b • v‖ ≤ D := by
    rw [add_right_comm]
    apply tileSweep_segment_bound _ _ _ _ ha
    · simpa [add_right_comm] using H i hi 1 (by simp)
    · simpa [sub_eq_add_neg, add_right_comm] using H i hi (-1) (by simp)
  rw [add_assoc, add_comm (s • c)]
  apply tileSweep_segment_bound _ _ _ _ hs
  · simpa [add_comm, add_left_comm, add_assoc] using J 1 (by simp)
  · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using J (-1) (by simp)

theorem tileSweep_four_edges_and_one_velocity (c u v : Space) (D s a b : ℝ)
    (h : ∀ i ∈ ({1,-1} : Set ℝ), ∀ j ∈ ({1,-1} : Set ℝ),
      ∀ k ∈ ({1,-1} : Set ℝ), ‖i • c + j • u + k • v‖ ≤ D)
    (hn : 0 < max |s| (max |a| |b|)) :
    ‖s • c + a • u + b • v‖ ≤ D * max |s| (max |a| |b|) := by
  let M := max |s| (max |a| |b|)
  have hp : 0 < M := hn
  have frac (x : ℝ) (hx : |x| ≤ M) : |x/M| ≤ 1 := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_one hp).2 hx
  have H := tileSweep_cube_bound c u v D (s/M) (a/M) (b/M) h
    (frac s (le_max_left _ _))
    (frac a ((le_max_left _ _).trans (le_max_right _ _)))
    (frac b ((le_max_right _ _).trans (le_max_right _ _)))
  have he (x : ℝ) : M*(x/M) = x := by field_simp
  calc
    ‖s • c + a • u + b • v‖ =
        ‖M • ((s/M) • c + (a/M) • u + (b/M) • v)‖ := by
          simp only [smul_add, smul_smul, he]
    _ = M * ‖(s/M) • c + (a/M) • u + (b/M) • v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    _ ≤ M * D := mul_le_mul_of_nonneg_left H hp.le
    _ = D * max |s| (max |a| |b|) := mul_comm _ _
```

The tested finite menus are exhausted where indicated. Finer meshes, different tile boundaries, and multiple additional velocities for which no single section works remain open. No strict deficit survived both consistent affine pricing and a pointwise cover check.
