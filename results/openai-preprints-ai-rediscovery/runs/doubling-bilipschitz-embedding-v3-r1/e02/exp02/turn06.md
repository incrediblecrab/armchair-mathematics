REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The transverse obstruction gives the proposed strict stretch gain. The obstacle is iterating it with a uniform doubling bound.** For the fixed-endpoint replacement with fresh directions on different chords, depth \(2m\) forces \(b^2\ge 2^m\). Even if directions are shared between branches, orthogonality just along each branch forces \(b\ge 2D\) at the depth prescribed by the gain, for the balanced replacement described below. The first bound has compile-confirmed Lean ingredients; the second is an informal proof.

**Local stretch gain.** Write \(\theta=s/(16D)\), with \(0<s\le1\) and \(D\ge1\). Divide the map by its actual maximum marked-pair stretch \(L\). The normalized map is 1-Lipschitz with lower scale at least \(1/D\). Extend it to \(Y\) by Kirszbraun, translate the image chord midpoint to zero, and let the image endpoints have longitudinal coordinates \(\pm\alpha\). For any longitudinal coordinate \(u\) of an image cloud point, the two leg bounds give
\[
(u+\alpha)^2,\ (u-\alpha)^2\le 1+r^2.
\]
If \(u\ge v\), adding the bounds for \(u+\alpha\) and \(v-\alpha\) gives
\[
2\alpha(u-v)+u^2+v^2\le 2(1+r^2-\alpha^2).
\]
If \(1-\alpha^2\le\theta\), then \(\alpha^2\ge15/16\), so \(\alpha\ge1/2\). Using \(r^2\le\theta\) and exchanging \(u,v\) if necessary gives exactly
\[
|u-v|\le(1+r^2-\alpha^2)/\alpha\le 4\theta=s/(4D).
\]

For two distinct cloud points at distance \(d\ge s\), their proxies are at least \(d-2\varepsilon\) apart. Passing from the proxy images to the extended cloud images loses at most \(2\varepsilon\); projecting off the chord loses at most \(|u-v|\). Thus the projected distance is at least
\[
(d-2\varepsilon)/D-2\varepsilon-s/(4D)
\ \ge\ d/D-s/(2D)\ \ge\ d/(2D),
\]
since \(D\ge1\) and \(4\varepsilon\le s/(4D)\). Projection preserves the upper scale 1. This contradicts the assumed obstruction in dimension \(k-1\). Consequently \(1-\alpha^2>\theta\): the maximizing pair stretches by **strictly more** than \(g=(1-\theta)^{-1/2}\) times the chord stretch.

With **exact cloud marks**, one can force a *leg* to attain the gain. Normalize by the maximum leg stretch instead. If \(a\) is the resulting global lower scale, the global upper scale is \(Da\), with \(Da\ge1\). The same longitudinal estimate uses only legs. The projected lower bound is now \(ad-s/(4D)\ge 3ad/4\), and the upper bound is \(Da\,d\). This would give distortion at most \(4D/3\), again forbidden. No extension or replacement of cloud-cloud pairs is needed in this version.

**Doubling test.** Take a template with two marks at opposite offsets \(\pm h\) from its center, \(0<h\le r\). When replacing every leg, keep one endpoint at zero and follow just the two children given by these marks. Start from a unit chord with other endpoint \(o\). Dilating the other endpoint at level \(j\) by \(2^j\) gives the recurrence
\[
p_0=o,\qquad p_{j+1}=p_j\pm h\|p_j\|u_j,\qquad u_j\perp p_j,\quad \|u_j\|=1.
\]
In particular \(\|p_j\|^2=(1+h^2)^j\). The final dilation is common to all leaves, so it does not change the doubling test.

For globally fresh axes, select one depth-\(2m\) leaf for each of the \(2^m\) histories through level \(m\), where \(m\ge1\). Put \(G=(1+h^2)^m\). Every leaf has squared distance \(G^2-1\) to \(o\). For two selected leaves the increments after level \(m\) are mutually orthogonal across the two paths and orthogonal to their past, so their final squared distance is their level-\(m\) squared distance plus \(2(G^2-G)\). Put \(\delta^2=2(G^2-G)\). Since \(\delta^2-(G^2-1)=(G-1)^2>0\), all leaves lie in the open \(2\delta\)-ball about any selected leaf, but are pairwise at least \(\delta\) apart. Two doubling covers give at most \(b^2\) open \(\delta/2\)-balls, each containing at most one leaf. This proves \(2^m\le b^2\), however small \(h>0\) is and even if extra points are available as centers.

There is also a bound **without cross-branch freshness**. Suppose only that the unit axes encountered on each individual path are orthonormal; an axis can depend on the entire history so far. Choose each sign by an independent fair coin. Write \(X=p_n-o\) and \(a_j=h(1+h^2)^{j/2}\). Pathwise orthogonality gives every leaf the same squared radius \(R^2=\sum_{j<n}a_j^2\). Set \(A=a_{n-1}^2\) for \(n\ge1\). For any unit vector \(w\), averaging the two signs at a node cancels the cross term in the squared scalar projection. Iterating and applying Bessel's inequality on each realized path gives
\[
\mathbb E\langle w,X\rangle^2
=\mathbb E\sum_{j<n}a_j^2\langle w,u_j\rangle^2
\le A\,\mathbb E\sum_{j<n}\langle w,u_j\rangle^2\le A.
\]
A \(3R\)-ball centered at one leaf contains all leaves. Two doubling covers give at most \(b^2\) centers of radius \(3R/4\). In coordinates translated by \(o\), any center \(z\) covering a leaf is nonzero and satisfies
\[
2\langle z,X\rangle>\|z\|^2+7R^2/16\ge R\|z\|,
\]
where the last difference is \((\|z\|-R/2)^2+3R^2/16\). Thus at each leaf at least one of the centers' unit directions has squared projection at least \(R^2/4\). Sum over the nonzero centers and average over leaves to obtain
\[
4b^2\ \ge\ R^2/A=\sum_{j=0}^{n-1}(1+h^2)^{-j}.
\]

In particular, take integer \(D\ge2\) and a depth sufficient to force a contradiction **using the proved gain**, so \(g^n\ge D\). Since \(s\le2h\le2r\) and \(r^2\le s/(16D)\), we have \(r\le1/(8D)\) and both \(h^2,\theta\le1/(64D^2)\). Bernoulli's inequality gives \(1-n\theta\le(1-\theta)^n\le D^{-2}\), hence \(n\ge48D^2\). The first \(32D^2\) terms of the displayed sum are each at least \(1-jh^2\ge1/2\), again by Bernoulli applied to \((1-h^2/(1+h^2))^j\). Therefore \(b\ge2D\).

**What remains open in this attack:** perpendicularity to the current chord does *not* imply orthogonality to ancestral axes. For example, with just the two opposite marks one can rotate the current chord direction by \(90^\circ\) in the same plane at every node. The bounds above rule out the tested fresh-axis implementations, not all choices of transverse copies. I have neither a uniform doubling construction using this freedom nor an obstruction covering every such choice.

**Lean status.** Turn 2 returned no output artifact, so I do not count its local-gain lemmas as compile-confirmed. Turn 5 did not compile: the residual projection identity was left with an unexpanded \(\|\langle e,v\rangle e\|^2\); mathematically this equals \(\langle e,v\rangle^2\|e\|^2=\langle e,v\rangle^2\). The branchwise variance and resulting \(b\ge2D\) bound above are not claimed as Lean theorems. The following are the compile-confirmed lemmas from Turns 3 and 4; Turn 4 had only an unused-`simp`-argument warning.

```lean
theorem transverse_two_cover_bound {S : Set RealL2} {b : ℕ}
    (hb : DoublingAtMost S b) {I : Type*} [Fintype I] (v : I → S)
    (x : S) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ i, dist (v i) x < 2*δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) :
    Fintype.card I ≤ b*b := by
  classical
  obtain ⟨C, hC, hcov⟩ := hb x (2*δ) (by linarith)
  have first (i : I) : ∃ e : C, dist (v i) (e : S) < δ := by
    obtain ⟨z, hz, hd⟩ := hcov (v i) (hin i)
    exact ⟨⟨z, hz⟩, by linarith⟩
  choose c hc using first
  have second (e : C) := hb (e : S) δ hδ
  choose B hB hBcov using second
  have leaf (i : I) : ∃ z : B (c i), dist (v i) (z : S) < δ/2 := by
    obtain ⟨z, hz, hd⟩ := hBcov (c i) (v i) (hc i)
    exact ⟨⟨z, hz⟩, hd⟩
  choose z hz using leaf
  let g (i : I) : (Σ e : C, ↥(B e)) := ⟨c i, z i⟩
  have inj : Function.Injective g := by
    intro i j eq
    by_contra hij
    have eqz : (z i : S) = (z j : S) :=
      congrArg (fun w : (Σ e : C, ↥(B e)) => (w.2 : S)) eq
    have h := dist_triangle (v i) (z i : S) (v j)
    rw [eqz, dist_comm (z j : S) (v j)] at h
    linarith [hz i, hz j, hsep i j hij, show dist (v i) (z j : S) < δ/2 from eqz ▸ hz i]
  calc
    Fintype.card I ≤ Fintype.card (Σ e : C, ↥(B e)) :=
      Fintype.card_le_of_injective g inj
    _ = ∑ e : C, (B e).card := by simp [Fintype.card_sigma]
    _ ≤ ∑ _e : C, b := Finset.sum_le_sum (fun e _ => hB e)
    _ ≤ b*b := by simpa using Nat.mul_le_mul_right b hC

theorem transverse_fresh_tail_obstruction {S : Set RealL2} {b m : ℕ}
    (hb : DoublingAtMost S b) (v : (Fin m → Bool) → S)
    (z : RealL2) {R t : ℝ} (hR : 0 < R) (ht : t < 1)
    (hradius : ∀ i, dist (v i).val z ^ 2 ≤ R^2*(1-t^2))
    (htails : ∀ i j, i ≠ j →
      2*R^2*(1-t) ≤ dist (v i) (v j)^2) :
    2^m ≤ b*b := by
  let δ := Real.sqrt (2*R^2*(1-t))
  have hrad : 0 < 2*R^2*(1-t) := by
    have := sub_pos.mpr ht
    positivity
  have hδ : 0 < δ := Real.sqrt_pos.2 hrad
  have hδsq : δ^2 = 2*R^2*(1-t) := Real.sq_sqrt hrad.le
  have hgap : R^2*(1-t^2) < δ^2 := by
    rw [hδsq]
    nlinarith only [mul_pos (sq_pos_of_pos hR) (sq_pos_of_pos (sub_pos.mpr ht))]
  have hz (i) : dist (v i).val z < δ := by
    by_contra! h
    exact (not_le_of_gt ((hradius i).trans_lt hgap))
      (pow_le_pow_left₀ hδ.le h 2)
  let o : Fin m → Bool := fun _ => false
  have hin (i) : dist (v i) (v o) < 2*δ := by
    change dist (v i).val (v o).val < 2*δ
    have h := dist_triangle (v i).val z (v o).val
    rw [dist_comm z (v o).val] at h
    linarith [hz i, hz o]
  have hsep (i j) (hij : i ≠ j) : δ ≤ dist (v i) (v j) := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (dist_nonneg : 0 ≤ dist (v i) (v j)) (by decide : 2 ≠ 0)
    linarith only [hlt, hδsq, htails i j hij]
  simpa using transverse_two_cover_bound hb v (v o) hδ hin hsep

theorem transverse_fresh_leg_geometry {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (h : ℝ) (o : E) (ho : ‖o‖^2 = 1)
    (p e : I → ℕ → E)
    (hstart : ∀ i, p i 0 = o)
    (hstep : ∀ i n, n < m+m → p i (n+1) = p i n + e i n)
    (hsize : ∀ i n, n < m+m → ‖e i n‖^2 = h^2 * ‖p i n‖^2)
    (hpast : ∀ i j n, n < m+m → inner ℝ (p i n) (e j n) = 0)
    (hroot : ∀ i n, n < m+m → inner ℝ o (e i n) = 0)
    (htail : ∀ i j, i ≠ j → ∀ n, m ≤ n → n < m+m →
      inner ℝ (e i n) (e j n) = 0) :
    (∀ i, dist (p i (m+m)) o ^ 2 = (1+h^2)^(m+m) - 1) ∧
    (∀ i j, i ≠ j →
      dist (p i (m+m)) (p j (m+m)) ^ 2 =
        dist (p i m) (p j m) ^ 2 + 2*((1+h^2)^(m+m) - (1+h^2)^m)) := by
  have swap (x y : E) : inner ℝ y x = inner ℝ x y := by apply real_inner_comm
  have flip {x y : E} (hxy : inner ℝ x y = 0) : inner ℝ y x = 0 :=
    (swap x y).trans hxy
  have subSq (x y : E) : dist x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2*inner ℝ x y := by
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, swap x y]
    ring
  have len (i : I) (n : ℕ) (hn : n ≤ m+m) : ‖p i n‖^2 = (1+h^2)^n := by
    induction n with
    | zero => simp [hstart, ho]
    | succ n ih =>
      have hn' : n < m+m := by omega
      have ort := hpast i i n hn'
      have py : ‖p i n + e i n‖^2 = ‖p i n‖^2 + ‖e i n‖^2 := by
        simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          ort, flip ort, add_zero, zero_add]
      rw [hstep i n hn', py, hsize i n hn', ih hn'.le, pow_succ]
      ring
  have rootIP (i : I) (n : ℕ) (hn : n ≤ m+m) : inner ℝ (p i n) o = 1 := by
    induction n with
    | zero => rw [hstart, real_inner_self_eq_norm_sq, ho]
    | succ n ih =>
      have hn' : n < m+m := by omega
      rw [hstep i n hn', inner_add_left, flip (hroot i n hn'), add_zero, ih hn'.le]
  have tailIP (i j : I) (hij : i ≠ j) (n : ℕ) (hn : n ≤ m) :
      inner ℝ (p i (m+n)) (p j (m+n)) = inner ℝ (p i m) (p j m) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : m+n < m+m := by omega
      have ht := htail i j hij (m+n) (by omega) hn'
      rw [Nat.add_succ, hstep i (m+n) hn', hstep j (m+n) hn']
      simp only [inner_add_left, inner_add_right, hpast i j _ hn',
        flip (hpast j i _ hn'), ht, add_zero, zero_add]
      exact ih (by omega)
  constructor
  · intro i
    rw [subSq, len i _ le_rfl, ho, rootIP i _ le_rfl]
    ring
  · intro i j hij
    rw [subSq, subSq (p i m) (p j m), tailIP i j hij m le_rfl,
      len i _ le_rfl, len j _ le_rfl, len i m (by omega), len j m (by omega)]
    ring
```
