**None of the three proposed constructions gives a counterexample.** Classical class and torus counts give lower bounds above \(89/325\) in every listed case. This rules out these candidates, not a counterexample in another action.

The pre-existing sources I would use are the *ATLAS of Finite Groups* (1985) for the \(G_2(4)\) rank-three action, Carter’s *Finite Groups of Lie Type* (1985) for rational maximal tori, and G. E. Wall’s “On the conjugacy classes in the unitary, symplectic and orthogonal groups” (1963) for classical-group primary components and centralizers. The bounds below are deductions from those techniques, not claims that the sources state these derangement proportions.

### \(G_2(4)\) on \(416\) points: an order-\(15\) class settles it

The useful rank-three data are the subdegrees \(1,100,315\). The two stabilizers of **distinct** ordered point pairs therefore have orders \(6048\) and \(1920\). Neither is divisible by \(25\), but the second is divisible by \(5\). Consequently every Sylow \(5\)-subgroup fixes exactly one point, whereas some element \(t\) of order \(5\) fixes at least two. Existence of a fixed point for each Sylow subgroup also follows from \(5\nmid416\).

Here \(C_G(t)\cong C_5\times A_5\). One way to recover this centralizer is to take the torus \(C_5^2\): the six root kernels are the six distinct lines modulo \(5\), so each nonidentity element has rank-one semisimple centralizer and a torus factor of order \(5\).

Now \(C_G(t)\) is transitive on the points fixed by \(t\). Indeed, each such point stabilizer contains a Sylow \(5\)-subgroup containing \(t\); these subgroups are abelian, are conjugate in \(C_G(t)\), and each fixes a unique point. Thus the number of fixed points divides \(300/25=12\). It is greater than one and congruent to \(416\bmod 5\), so it is **six**. Its point stabilizers in \(C_G(t)\) have order \(50\).

Take an element \(h\) of order \(3\) in \(C_G(t)\). It fixes none of those six points, so \(th\) is a derangement: a point fixed by \(th\) would be fixed by both its \(5\)-part and its \(3\)-part. Moreover \(C_G(th)=C_{C_G(t)}(h)\) has order \(15\). This one class, disjoint from the order-\(13\) and order-\(21\) classes, gives
\[
\delta(G)\ \ge\ \frac{2}{13}+\frac{2}{21}+\frac1{15}
=\frac{431}{1365}>\frac{89}{325}.
\]

### Unitary frames: long torus blocks rule out all nine dimensions

Work in \(\mathrm{SU}_n(2)\); its center fixes every frame. For \(n/2<d\le n\), use a unitary torus block of order \(T_d=2^d-(-1)^d\). If a prime \(r\) divides \(T_d\) exactly once and \(\operatorname{ord}_r(-2)=d\), elements on the block with nontrivial \(r\)-part have a full eigenvalue orbit of length \(d\) under \(\lambda\mapsto\lambda^{-2}\). The block is unique. Its normalizer quotient has order \(d\), so these elements account for a proportion \((r-1)/(rd)\), allowing arbitrary action on the orthogonal complement. Imposing determinant one does not change this proportion: a nonzero complement realizes all determinants, and for \(d=n\) the torus shrinks by a factor of three without losing any \(r\)-part.

Different listed block lengths are disjoint because they exceed \(n/2\). When \(r>n\), the frame stabilizer \(3^n:S_n\) in the full unitary group has no such prime divisor.

| \(n\) | Disjoint contributions | Lower bound for \(\delta\) |
|---|---|---:|
| \(4\) | Order \(5\); one order-\(12\) class | \(1/5+1/12\) |
| \(5\) | \((d,r)=(5,11)\); order \(15\) in type \((4,1)\) | \(2/11+2/15\) |
| \(6\) | \((5,11),(6,7)\) | \(2/11+1/7\) |
| \(7,8\) | \((5,11),(7,43)\) | \(2/11+6/43\) |
| \(9,10,11,12\) | \((7,43),(8,17),(9,19)\) | \(6/43+2/17+2/19\) |

The two exceptional entries use the **unordered** frame stabilizer, not a line stabilizer. In dimension four, a determinant-one monomial element inducing a \(4\)-cycle has fourth power one; all other cycle types lack an order-\(4\) part. Thus order \(12\) is absent. An explicit class is \((\omega u)\perp1\), where \(\omega\) has order three and \(u\) is regular unipotent in \(\mathrm{GU}_3(2)\); its special-unitary centralizer has order \(12\). In dimension five, an order-\(15\) monomial element would have to induce a \(5\)-cycle, but its fifth power is the label product, which is one. The special-unitary torus of type \((4,1)\) is cyclic of order \(15\); its eight generators are regular and its normalizer quotient has order four, giving \(8/(15\cdot4)=2/15\).

### Orthogonal families: two primary polynomials suffice

There is a shortcut that avoids the family-splitting issue altogether. If \(g\) fixes a maximal totally singular space \(W\), then \(W=W^\perp\) and \(V/W\cong W^*\) as \(g\)-modules. **Every self-reciprocal irreducible polynomial must therefore have even multiplicity in the characteristic polynomial.** Odd multiplicity certifies a derangement on *both* families. Just two polynomials suffice:
\[
X^2+X+1,\qquad X^4+X^3+X^2+X+1.
\]

Here is an exact recurrence for the count, to make the numerical cutoff reproducible. Normalize masses by the order of the **full** orthogonal group of each sign \(e\in\{+1,-1\}\). Initially the Dickson-even masses are \(a_{0,+}=1,\ a_{0,-}=0\), and \(a_{m,e}=1/2\) for \(1\le m\le6\). Process the two polynomials in turn, taking \(d=1,2\) respectively. Put
\[
u_k=\frac{(2^d)^{k(k-1)/2}}{\prod_{i=1}^k((2^d)^i-(-1)^i)},\qquad u_0=1.
\]
This is the unipotent mass in \(\mathrm{GU}_k(2^d)\). A primary summand of multiplicity \(k\) has dimension \(2dk\), sign \((-1)^k\), and even Dickson invariant. Strip off that primary part in increasing order of \(m\), then restore only its even multiplicities:
\[
 b_{m,e}=a_{m,e}-\sum_{1\le k\le m/d}u_k b_{m-dk,e(-1)^k},
 \qquad
 a'_{m,e}=\sum_{0\le 2j\le m/d}u_{2j}b_{m-2dj,e}.
\]
Replace \(a\) by \(a'\) before processing the next polynomial. The resulting lower bound for either family is \(L_m=1-2a_{m,+}\), the factor two converting back to normalization by \(|\Omega^+_{2m}(2)|\).

This gives \(L_4=1699/6075>89/325\), and \(\lfloor100L_5\rfloor=34,\ \lfloor100L_6\rfloor=36\). Thus even the elements certified to fix **neither** family already exceed the cutoff; no class that distinguishes the two families is needed.
