**None of the four proposed actions is a counterexample.** The exact derangement proportions for McL and the two frame actions are \(4742/9625\), \(31/80\), and \(2819/5280\), respectively. For \(E_8(2)/P_8\), three Weyl classes and a counting bound give \(\delta>7/25=91/325\), without enumerating all 112 classes. These exclusions are consistent with Question 2.24, not a proof of it.

### McL on 275 vertices

The ordinary McL table in the *Atlas of Finite Groups* suffices. Summing the degree-\(1,22,252\) character rows gives the following zero columns, identified by element order and centralizer order. Each column contributes \(1/|C_G(g)|\) to \(\delta\).

| Element order | Centralizer order | Number of zero columns |
|---:|---:|---:|
| 5 | 750 | 1 |
| 10 | 30 | 1 |
| 11 | 11 | 2 |
| 14 | 14 | 2 |
| 15 | 30 | 2 |
| 30 | 30 | 2 |

Thus the mass **apart from \(11A,11B\)** is
\[
\frac1{750}+\frac1{30}+\frac2{14}+\frac2{30}+\frac2{30}
=\frac{272}{875}>\frac{329}{3575}.
\]
In fact the two order-\(14\) classes alone exceed the required extra mass. The full table extraction is reproducible in GAP as:

```gap
t := CharacterTable("McL");;
p := Sum(Filtered(Irr(t), x -> x[1] in [1,22,252]));;
z := Filtered([1..NrConjugacyClasses(t)], i -> p[i] = 0);;
List(z, i -> [ClassNames(t)[i], SizesCentralizers(t)[i]]);
```

### The two unitary frame actions

Wall’s classical work on conjugacy in finite unitary groups gives a way to count **setwise** frame stabilizers, not just fixed lines. The stabilizer in \(SU_n(2)\) has order \(3^{n-1}n!\). Also, for \(n=4,5\), the full unitary group is the direct product of \(SU_n(2)\) and its scalar group of order three. Thus its determinant-one classes do not split on passage to \(SU_n(2)\).

| \(n\) | Frames | \(|G|\) | Derangements \(D\) | \(\delta\) | \(325D-89|G|\) |
|---:|---:|---:|---:|---:|---:|
| 4 | 40 | 25,920 | 10,044 | \(31/80\) | 957,420 |
| 5 | 1,408 | 13,685,760 | 7,306,848 | \(2819/5280\) | 1,156,692,960 |

The class test is that a frame-fixing element must be conjugate to a monomial matrix. Each cycle of length \(k\) supplies one cyclic block with polynomial \(X^k-c\), \(c\in\mathbb F_4^\times\). In Wall’s parametrization the eigenvalue orbits are under \(x\mapsto x^{-2}\). For linear eigenvalues, Jordan parts \(1,2,4\) can each be supplied by a single cycle; parts \(3,5\) cannot. Degree-three orbits are supplied by 3-cycles. A degree-four orbit consists of \(\lambda\) times the four primitive fifth roots, and can occur in a frame stabilizer only in a 5-cycle with accompanying linear eigenvalue **the same** \(\lambda\). No degree-five orbit occurs in a frame stabilizer.

Keeping determinant one and applying the unitary class-size formula to the excluded types gives these derangement class sizes, with repetitions indicated:

- \(n=4:\quad 5184,\ 540,\ 2\times2160.\)
- \(n=5:\quad 2\times1244160,\ 2\times912384,\ 855360,\ 35640,\ 2\times570240,\ 11880,\ 2\times190080,\ 380160,\ 2\times95040.\)

There is also a short exclusion for \(n=5\): the first two pairs are the order-\(11\) classes and the order-\(15\) classes with mismatched accompanying eigenvalue. Together they contribute \(2/11+2/15=52/165>89/325\).

### \(E_8(2)\) on \(P_8\)-cosets

The useful classical tools here are Steinberg’s connected-centralizer and semisimple-class counts, Carter’s maximal-torus parametrization, and Springer’s regular Weyl elements. The following bound is a deduction from those tools.

Choose \(w\) uniformly in \(W(E_8)\). Write \(t_w=|T_w|=\det(2I-w)\), let \(m_w\) count the torus points not conjugate into the rational Levi, and put \(X_w=m_w/t_w\), \(d=\mathbb E X_w\). Maximal-torus averaging gives **\(\delta\ge d\)**: in a connected semisimple centralizer the number of rational maximal tori equals the number of unipotent elements. Thus \(d\) counts the proportion of group elements whose semisimple part misses the Levi; all of them miss the parabolic.

The key extra constraint is **\(\mathbb E m_w\ge128\)**. In fact \(\mathbb E m_w\) counts the *classes* missing the Levi, without weighting by their sizes. Each Frobenius-stable Weyl orbit contributes exactly one to this expectation: counting pairs \((w,x)\) in that orbit with \(wF(x)=x\) gives \(|W|\) pairs. There are \(2^8=256\) semisimple classes in \(E_8(2)\), whereas the rational Levi is \(E_7(2)\) and has only \(2^7=128\).

Use one regular Weyl class of each of the following orders. The indicated primes have multiplicative orders \(15,20,24\), respectively, for the base 2, so none divides \(|E_7(2)|\).

| Order of \(w\) | \(|C_W(w)|\) | \(t_w=\Phi_{|w|}(2)\) | Absent prime | Lower bound on \(m_w\) |
|---:|---:|---:|---:|---:|
| 15 | 30 | 151 | 151 | 150 |
| 20 | 20 | 205 | 41 | 200 |
| 24 | 24 | 241 | 241 | 240 |

Let \(S\) be the union of these three Weyl classes. Their contributions give
\[
\mathbb E[X_w1_S]\ \ge\ \frac5{151}+\frac2{41}+\frac{10}{241}>\frac3{25},
\qquad
\mathbb E[(256-t_w)X_w1_S]\ \ge\
105\frac5{151}+51\frac2{41}+15\frac{10}{241}>6.
\]

Finally, expanding \(\det(2I-w)\) in the exterior-power characters of the reflection representation gives
\[
\mathbb E t_w=256,\qquad
\mathbb E(t_w-256)^2=\sum_{i=0}^8 4^i-256^2=21845,
\]
by orthogonality of those characters. If \(d\le7/25\), then \(0\le X_w\le1\) gives \(\mathbb E[X_w^2 1_{S^c}]<4/25\). Cauchy–Schwarz on \(S^c\) now yields the contradiction
\[
128\ \le\ \mathbb E m_w
=\mathbb E[t_wX_w]
<256\frac7{25}-6+\sqrt{21845\frac4{25}}
<126.
\]
Hence **\(\delta(E_8(2)/P_8)\ge d>7/25>89/325\)**. This last certificate needs neither an \(E_8(2)\) character table nor an assumption that every element whose semisimple part meets the Levi fixes a parabolic.
