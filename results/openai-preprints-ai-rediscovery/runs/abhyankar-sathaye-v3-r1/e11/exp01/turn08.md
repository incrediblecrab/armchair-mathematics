REPORT:
Neither `answer_P` nor `answer_notP` was proved. The quadratic shear does give a strict degree decrease, and it straightens an entire class of generating presentations in one step. The obstruction is finding its parameter: even for a presentation of a coordinate plane satisfying the quadratic leading relation, **no parameter in the fixed invariant algebra need lower the degree of \(Y\)**.

**Verified degree decrease.** Write \(\Delta=ZX+Y^2\). For \(h\in\mathbb C[Z,\Delta]\), the substitution
\[
S_h(X,Y,Z)=(X+2Yh-Zh^2,\;Y-Zh,\;Z)
\]
fixes \(Z\) and \(\Delta\), since \(Z(X+2Yh-Zh^2)+(Y-Zh)^2=\Delta\). It therefore fixes \(h\), and substitution with \(-h\) is its inverse.

Let \(x,y,z\) be the residues, \(d=zx+y^2\), and \(x',y'\) their repaired values. Suppose \(\deg d<2\deg y\) and \(\deg y'<\deg y\), using total degree. Then \(\deg(zx)=2\deg y\), because \(zx=d-y^2\). Also \(\deg(zh)=\deg y\), because \(zh=y-y'\). Thus \(\deg z\leq\deg y\) and \(\deg x=2\deg y-\deg z>0\). If \(x'=0\), its degree has dropped. Otherwise
\[
\deg z+\deg x'=\deg(d-(y')^2)
\leq\max(\deg d,2\deg y')<2\deg y=\deg z+\deg x.
\]
This is the compiled `quad_shear_strict_drop`; it does not assume the degree drop of \(x'\).

Both requested kinds of example compiled:

| Residues \((x,y,z)\) | Invariant parameter | Repaired residues |
|---|---|---|
| \((-2t^3-st^4,\ t+st^2,\ s)\) | \(h=d=t^2\) | \((0,t,s)\) |
| \((s^3+t-2ta-sa^2,\ t+sa,\ s)\), \(a=st+t^2\) | \(h=d-s^4=a\) | \((s^3+t,t,s)\) |

In the second example \(d=s^4+st+t^2\): subtracting \(s^4\) **inside the invariant algebra** supplies the parameter. The total degrees of \(x,y\) drop from \((5,3)\) to \((3,1)\).

**Verified existence theorem for a monic quadratic invariant.** Suppose \(x,y\in\mathbb C[s,t]\), \(t\in\mathbb C[s][x,y]\), and
\[
sx+y^2=t^2+f(s).
\]
Then there exist \(K(s,U)\), \(g(s)\), and \(\epsilon\in\{1,-1\}\) such that the single ambient shear with parameter \(K(Z,\Delta)\) changes the residues to \((g(s),\epsilon t,s)\). Here the parameter is a conclusion, not an assumption.

To see why, write \(y=E(s,t^2)+tO(s,t^2)\), and let a bar denote \(t\mapsto-t\). Invariance of \(d\) gives
\[
s(x-\bar x)=-(y-\bar y)(y+\bar y).
\]
Consequently \(y-\bar y\) divides \(s(r-\bar r)\) for \(r=x,y\) and for \(r\in\mathbb C[s]\). This divisibility is closed under addition and multiplication, by \(ab-\bar a\bar b=(a-\bar a)b+\bar a(b-\bar b)\). Apply it to \(r=t\). Cancelling \(2t\) shows \(O(s,t^2)\mid s\); hence it has \(t\)-degree zero and equals \(c(s)\) with \(c\mid s\).

At \(s=0\),
\[
(y(0,t)-t)(y(0,t)+t)=f(0).
\]
If \(f(0)\ne0\), both factors are constant, contrary to their difference \(2t\). Hence \(f(0)=0\) and \(y(0,t)=\epsilon t\). Comparing even and odd parts gives \(E(0,U)=0\) and \(c(0)=\epsilon\). Since \(c\mid s\), this forces \(c=\epsilon\). Write \(E=sH\) and \(f=sg\). Taking \(K(s,U)=H(s,U-f(s))\) now gives \(y'=\epsilon t\), and \(sx'=d-(y')^2=f=sg\) gives \(x'=g\).

For a quotient parametrization with kernel \((F)\), the coordinate conclusion in this case follows: the repaired map has kernel \((X-g(Z))\), since \(Y,Z\) map to the algebraically independent generators \(\epsilon t,s\). Undoing the shear identifies \(F\), up to a nonzero scalar, with the image of the graph coordinate \(X-g(Z)\). The Lean theorem proves the repair equations; this last kernel argument is a paper corollary.

The exact successful Lean proof texts are the complete **turn 2** block (`quad_ambient_shear`, `quad_shear_strict_drop`, `quad_shear_pilot`, `quad_shear_second_chart`), **turn 3** block (`quad_difference_divides_axis`, `quad_reflection_odd_is_base_divisor`), and **turn 6** block (all private helpers and `quad_monic_invariant_repair`). Each exited 0 without `sorry` in the submitted block. The strongest theorem's Lean statement was:

```lean
theorem quad_monic_invariant_repair (x y : (ℂ[X])[X]) (f : ℂ[X])
    (hd : Polynomial.C Polynomial.X * x + y^2 = Polynomial.X^2 + Polynomial.C f)
    (ht : Polynomial.X ∈ Algebra.adjoin (ℂ[X])
      ({x,y,Polynomial.C Polynomial.X} : Set (ℂ[X])[X])) :
    ∃ (K : (ℂ[X])[X]) (e : ℂ) (g : ℂ[X]), (e = 1 ∨ e = -1) ∧
      let z : (ℂ[X])[X] := Polynomial.C Polynomial.X
      let h := K.comp (z*x + y^2)
      y - z*h = Polynomial.X * Polynomial.C (Polynomial.C e) ∧
      x + 2*y*h - z*h^2 = Polynomial.C g
```

**Fixed-axis obstruction, proved on paper.** Take \(z=s,\ y=t+st^2,\ x=-2t^3-st^4-y\). Then
\[
d=(1-s^2)t^2-st,\qquad d+sy=t^2,\qquad t=y-s(d+sy).
\]
Thus the residues generate \(\mathbb C[s,t]\) and \(\deg d=4<6=2\deg y\). Nevertheless no \(h=K(s,d)\) lowers the total degree of \(y\). Indeed, if \(r=y-sK(s,d)\) had total degree at most two, it would have \(t\)-degree at most two. Since \(d\) has \(t\)-degree two over the domain \(\mathbb C[s]\), any \(K\) of \(U\)-degree at least two would give an uncancellable term of \(t\)-degree at least four. Thus \(K=A(s)U+B(s)\). The coefficient of \(t^2\) in \(r\) is then
\[
s-sA(s)(1-s^2).
\]
It takes values \(0\) at \(s=0\) and \(1\) at \(s=1\), so is nonconstant. This contradicts total degree at most two. The turn 7 formalization did **not** compile: two coefficient goals remained.

This example is not a counterexample to \(P\). The ambient linear change \(X\mapsto X+Y\) replaces the invariant residue \(d\) by \(d+sy=t^2\), restoring the pilot exactly. What fails is universal descent with **fixed** \(Z,\Delta\); repeated shears with those invariants only add their parameters. The unresolved step is to choose changes of the quadratic chart for arbitrary quotient presentations and prove termination.
