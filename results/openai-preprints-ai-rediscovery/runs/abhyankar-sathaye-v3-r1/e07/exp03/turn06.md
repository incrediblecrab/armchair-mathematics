REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The infinity test cannot be necessary, even for coordinates:** for every finite set \(S\subset\mathbb C\), there is a three-variable coordinate whose set of asymptotic critical values is *exactly* \(S\). For each \(c\in S\), the graph closure contains an entire projective line at infinity above \((c,0)\), and one witnessing arc lies entirely in \(F=c\). Thus the test remains sufficient when it gives an empty boundary, but proving emptiness from the polynomial-quotient hypothesis is impossible.

**Construction.** Write \(u=xz\). The Lean result below proves that
\[
F=x^m y+z\,r(u)^2+h(u)
\]
is a coordinate for every \(m\in\mathbb N\) and \(r,h\in\mathbb C[u]\) with \(r(0)\ne0\). The key point is that at \(x=0\) the tail specializes to \(r(0)^2z+h(0)\), with nonzero slope, so the supplied inverse-modulo-\(x^m\) theorem applies.

For the boundary calculation, take \(m=2\). Given nonempty \(S=\{c_1,\ldots,c_d\}\), choose distinct nonzero \(\alpha_1,\ldots,\alpha_d\) and put \(r=\prod_i(u-\alpha_i)\). By the Chinese remainder theorem choose \(h\) of degree \(<2d\) with \(h\equiv c_i\bmod (u-\alpha_i)^2\) for each \(i\). Thus \(h(\alpha_i)=c_i\) and \(h'=rL\) with \(\deg L<d\) or \(L=0\).

**Excluding all other boundary values.** Use projective coordinates \([W:X:Y:Z]=[1:x:y:z]\). A point of the graph closure at infinity above \((c,0)\) is a limit of graph points: the affine graph is Zariski open dense in its complex algebraic closure, hence Euclidean dense. Along such a sequence, \(\|(x,y,z)\|\to\infty\), \(F\to c\), and all nine products \(v_i\partial_j F\to0\). In particular \(\nabla F\to0\). Since \(F_y=x^2\), we have \(x\to0\) and \(x^2y=yF_y\to0\). The projective limit therefore lies on \(W=X=0\).

Set
\[
K=r+2ur'+xL,\qquad F_z=rK.
\]
As a polynomial in \(u\), \(F_z\) has degree \(2d\), fixed nonzero leading coefficient \(1+2d\), and bounded remaining coefficients as \(x\to0\). Hence \(F_z\to0\) forces \(u\) bounded. Pass to a subsequence with \(u\to\alpha\). Then \(B=F-x^2y-h(u)=zr^2\) is bounded, so \(xB=ur^2\to0\). The possibility \(\alpha=0\) is excluded by \(F_z\to r(0)^2\ne0\) in that case. Thus \(\alpha=\alpha_i\) for some \(i\). Now \(K\to2\alpha_i r'(\alpha_i)\ne0\), while
\[
KB=r\,zF_z\longrightarrow0.
\]
Consequently \(B\to0\) and \(c=h(\alpha_i)=c_i\).

**Attaining the whole line.** Fix \(\alpha=\alpha_i\). The arc \((x,y,z)=(s,0,\alpha/s)\) has \(F=c_i\) and \(\nabla F=(0,s^2,0)\) identically for \(s\ne0\). For the other directions, set \(x=s,\ u=\alpha+b s^2,\ z=u/s\), and choose
\[
y=-\frac{2z^2rr'+zh'}{2s},
\]
so that \(F_x=0\) exactly. Since \(r=r'(\alpha)b s^2+O(s^4)\) and \(h'=rL\), we get \(sy\to-\alpha^2r'(\alpha)^2b\). All coordinates are \(O(|s|^{-1})\), while \(F_y,F_z=O(|s|^2)\); hence all nine products tend to zero. Also \(x^2y\to0\) and \(zr^2\to0\), so \(F\to c_i\). The projective endpoints are
\[
[0:0:-\alpha^2r'(\alpha)^2b:\alpha],\qquad b\in\mathbb C.
\]
They fill the chart \(Z\ne0\) of the line, and closedness supplies the remaining point. This proves the claimed equality of boundary sets, not just containment in an unsaturated system of homogenized equations.

The exact computations gave the calibrations: \(F=z\) has empty boundary since the three products \(v_iF_z\) are the coordinates themselves. For \(F=x+x^2y\), \(xF_y=x^3\) forces \(X=0\) at infinity above \((0,0)\); the arcs \((s,-1/(2s),b/s)\) fill a dense chart of that line. For the coordinate family, the explicit choice \(r=1-u^2,\ h=2+3u-u^3\) gave precisely the two boundary values \(0,4\).

**Compiled Lean result.** The coordinate-family proof compiled without `sorry`; the boundary classification above is an argument over \(\mathbb C\), not a Lean theorem. The Lean variable order is \((x,z,y)\).

```lean
namespace Problem

open scoped Polynomial

noncomputable def infinityAtProduct (r : ℂ[X]) : (ℂ[X])[X] :=
  (r.map (Polynomial.C : ℂ →+* ℂ[X])).comp
    (Polynomial.C (Polynomial.X : ℂ[X]) * Polynomial.X)

private theorem infinityAtProduct_specializes (r : ℂ[X]) :
    (infinityAtProduct r).map (Polynomial.evalRingHom (0 : ℂ)) =
      Polynomial.C (r.eval 0) := by
  have hi : (Polynomial.evalRingHom (0 : ℂ)).comp
      (Polynomial.C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by
    apply RingHom.ext
    intro a
    exact Polynomial.eval_C
  have hz : (Polynomial.C (Polynomial.X : ℂ[X]) * Polynomial.X).map
      (Polynomial.evalRingHom (0 : ℂ)) = Polynomial.C 0 := by simp
  rw [infinityAtProduct, Polynomial.map_comp, Polynomial.map_map, hi,
    Polynomial.map_id, hz, Polynomial.comp_C]

noncomputable def infinityTail (r h : ℂ[X]) : (ℂ[X])[X] :=
  Polynomial.X * infinityAtProduct r ^ 2 + infinityAtProduct h

theorem infinityFamily_coordinate (m : ℕ) (r h : ℂ[X]) (hr : r.eval 0 ≠ 0) :
    IsCoordinate 3
      (planeCoeffHom ((Polynomial.X : ℂ[X]) ^ m) * MvPolynomial.X 2 +
        (infinityTail r h).eval₂ planeCoeffHom (MvPolynomial.X 1)) := by
  let k := (Polynomial.X : ℂ[X]) ^ m
  have hk : k ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hf (a : ℂ) (ha : k.IsRoot a) :
      ∃ b c : ℂ, b ≠ 0 ∧ (infinityTail r h).map (Polynomial.evalRingHom a) =
        Polynomial.C b * Polynomial.X + Polynomial.C c := by
    have H : a ^ m = 0 := by simpa [k, Polynomial.IsRoot.def] using ha
    have e : a = 0 := by
      by_contra hn
      exact pow_ne_zero m hn H
    subst a
    refine ⟨r.eval 0 ^ 2, h.eval 0, pow_ne_zero _ hr, ?_⟩
    simp only [infinityTail, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_pow, infinityAtProduct_specializes, map_pow, mul_comm]
  obtain ⟨d, hl, hr'⟩ := inverse_mod_of_linear_fibers k hk (infinityTail r h) hf
  exact coordinate_of_inverse_mod k hk _ d hl hr'

end Problem
```
