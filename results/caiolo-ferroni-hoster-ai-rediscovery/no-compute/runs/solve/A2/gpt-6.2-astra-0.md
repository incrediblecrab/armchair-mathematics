**Conjecture 7.3 is false.** There is a simple rank-five matroid \(M_{32}\) whose dual Chow polynomial has **no real zeros**. The construction uses hyperplane coalescence: it removes most hyperplanes containing exactly one auxiliary point while retaining every hyperplane containing two. The resulting quartic has a quadratic \(\gamma\)-polynomial with negative discriminant.

### The matroid

Let \(q\) be a prime power, \(U=\mathbb F_q^4\), and \(K=\mathbb F_{q^4}\). Fix bases \(e_1,\dots,e_4\) of \(U\) and \(\alpha_1,\dots,\alpha_4\) of \(K\) over \(\mathbb F_q\). For each linear map \(D:U\to K\), put
\[
\Gamma_D=\{(u,D(u)):u\in U\},\qquad
\phi(D)=\sum_{j=1}^4\alpha_jD(e_j).
\]
Write \(\mathbb P(W)\) for the one-dimensional subspaces of \(W\). Take the projective geometry on \(\mathbb P(U\oplus K)\), adjoin \(m=q^4\) coloops \(p_t\), one for each \(t\in K\), and call the direct sum \(Q\). Define the blocks
\[
H_D=\mathbb P(\Gamma_D)\cup\{p_{\phi(D)}\}.
\]
**The bases of \(M_q\) are the independent five-element sets of \(Q\) not contained in any \(H_D\).**

To verify this defines a matroid, apply the hyperplane coalescence criterion of Bérczi–Coron–Eur–Li, Lemma 3.7, to the rank-five truncation of \(Q\). Each \(H_D\) is a rank-five flat of \(Q\), so it contains the closure of each of its independent four-element subsets, also after truncation. Distinct blocks intersect in rank at most three. Indeed, if their auxiliary points differ, their intersection is contained in the intersection of two distinct four-dimensional graphs. If their auxiliary points agree, then \(\phi(D-D')=0\), and \(\ker\phi\) contains no rank-one map: writing such a map as \(e_j\mapsto c_jv\) would give \(v\sum_j c_j\alpha_j=0\), forcing every \(c_j=0\). Thus the graph intersection in this case has dimension at most two, and the shared auxiliary point adds just one. This proves the criterion. In particular, \(M_q\) is simple and its flats of ranks at most three are unchanged.

### Exact dual Chow polynomial

The following closed form gives the polynomial for the whole construction, including the counterexample \(q=32\). Write \(G(d,i)={d\brack i}_q\) for the Gaussian binomial coefficient, taken as zero when \(i>d\). Define an explicit vector \(V(d,e)\) using
\[
\begin{aligned}
p&=G(d,1)+e, & l&=G(d,2), & l'&=eG(d,1)+\binom e2,\\
h&=G(d,3), & h'&=eG(d,2), & h''&=\binom e2G(d,1)+\binom e3.
\end{aligned}
\]
Set
\[
V(d,e)=
\begin{pmatrix}
p-1-ql-l'+q^3h+qh'+h''\\
3-2p+(q-1)l+2(q^2+q)h+2(q+1)h'+4h''\\
l+l'-1
\end{pmatrix}.
\]
Then the exact quartic is
\[
\boxed{\displaystyle
H^*_{M_q}(x)=A+(4A+B)x+(6A+2B+C)x^2+(4A+B)x^3+Ax^4,
}
\]
where
\[
\boxed{\displaystyle
\begin{pmatrix}A\\B\\C\end{pmatrix}
=\sum_{j=0}^{4}G(8,4-j)\binom{q^4}{j}V(4-j,j)-V(8,q^4)
+q^{16}\bigl(V(4,1)-V(4,0)-G(4,3)V(3,1)\bigr).
}
\tag{1}
\]

Here is the flag calculation behind (1). By Caiolo–Ferroni–Hoster, Theorem 4.9, the three \(\gamma\)-coefficients in rank five are
\[
A=\beta(1234),\qquad
B=\beta(234)+\beta(134)+\beta(124),\qquad
C=\beta(24).
\]
All these rank sets contain \(4\). For \(T\subseteq\{1,2,3\}\), separating chains according to their hyperplane and applying flag inclusion–exclusion gives
\[
\beta_{M_q}(T\cup\{4\})
=\sum_{H\text{ hyperplane of }M_q}\beta_{M_q|H}(T)-\beta_Q(T).
\tag{2}
\]
The subtraction uses \(Q\) because all flags on ranks \(1,2,3\) were retained.

For a rank-\(d\) projective geometry with \(e\) coloops, \(V(d,e)\) is precisely
\[
\bigl(\beta(123),\ \beta(12)+\beta(13)+\beta(23),\ \beta(2)\bigr).
\]
Indeed, \(p\) counts points, and \(l,l'\) count geometric and two-point lines. The rank-three flats counted by \(h,h',h''\) are respectively projective planes, a projective line plus a coloop, and Boolean planes. They have respectively \(q^2+q+1,q+2,3\) points, the same respective numbers of lines, and \((q+1)(q^2+q+1),3(q+1),6\) point-line incidences. Substitution in flag inclusion–exclusion gives exactly the three entries displayed for \(V\).

Before coalescence there are \(G(8,4-j)\binom mj\) hyperplanes of type \((4-j,j)\). Each of the \(q^{16}\) blocks removes one hyperplane of type \((4,0)\) and \(G(4,3)\) of type \((3,1)\). None is removed twice, by the intersection bound. The new hyperplane contributes \(V(4,1)\), since its flats through rank three are those of a rank-four projective geometry plus one coloop. This proves (1) from (2).

### Exact certificate at \(q=32\)

Integer division in (1) gives
\[
\left(\left\lfloor\frac A{q^{22}}\right\rfloor,\
      \left\lfloor\frac B{q^{21}}\right\rfloor,\
      \left\lfloor\frac C{q^{21}}\right\rfloor\right)=(1,9,1).
\]
Thus the discriminant of \(A+By+Cy^2\) satisfies the strict integer bound
\[
B^2-4AC < (100-4q)q^{42}=-28q^{42}<0.
\]
For reproducibility, this is the complete integer evaluation of the quartic and certificate:
```python
from math import comb, prod

q = 32
m = q**4

def G(d, k):
    if k > d:
        return 0
    return (prod(q**(d-i) - 1 for i in range(k))
            // prod(q**(k-i) - 1 for i in range(k)))

def V(d, e):
    g, l, h = (G(d, i) for i in (1, 2, 3))
    p, lp = g + e, e*g + comb(e, 2)
    hp, hpp = e*l, comb(e, 2)*g + comb(e, 3)
    return (p-1-q*l-lp+q**3*h+q*hp+hpp,
            3-2*p+(q-1)*l+2*(q*q+q)*h+2*(q+1)*hp+4*hpp,
            l+lp-1)

A, B, C = (
    sum(G(8, 4-j)*comb(m, j)*V(4-j, j)[i] for j in range(5))
    - V(8, m)[i]
    + q**16*(V(4, 1)[i] - V(4, 0)[i] - G(4, 3)*V(3, 1)[i])
    for i in range(3)
)
coefficients = (A, 4*A+B, 6*A+2*B+C, 4*A+B, A)
assert (A//q**22, B//q**21, C//q**21) == (1, 9, 1)
```

Finally, for real \(x\ne-1\), put \(y=x/(1+x)^2\). The quartic equals \((1+x)^4(A+By+Cy^2)\), which cannot vanish because the quadratic has negative discriminant. At \(x=-1\) the quartic equals \(C>0\). Hence all four zeros of \(H^*_{M_{32}}\) are non-real.
