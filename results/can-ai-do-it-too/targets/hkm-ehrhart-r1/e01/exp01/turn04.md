REPORT:

**Both parts of Conjecture 4.10 are false.** For (i), \(H_{3,3,3,3}\) has exactly **7 of its 11 roots** on \(R\). For (ii), deleting a vertex from a largest part of \((3,3,3,3,2)\) gives \((3,3,3,2,2)\). **All 13 parent roots and all 12 deletion roots lie on \(R\), but they do not interlace.** This confirms the proposed hypothesis independently of the failure of (i).

**Exact polynomials.** Label these three types \(A=(3,3,3,3)\), \(B=(3,3,3,3,2)\), and \(C=(3,3,3,2,2)\). With \(d=\sum_j a_j-1\), their Ehrhart polynomials are
\[
H(s)=\frac{(2s+1)^{d\bmod 2}F(-(2s+1)^2)}{F(-1)},
\]
where the coefficients of \(F\), in descending order, are:
```text
A: 83571, -7615685, 189849198, -1602884250, 4965776431, -3452491665
B: 1278059, -203796502, 9911355597, -177499861396, 1199300771669, -3053747869302, 1935804366675
C: 220013, -27129498, 972506139, -12127443724, 54197184723, -80729265978, 15445462725
```

**Root certificate.** Write \(s=-\tfrac12+ix/2\), so the argument of \(F\) is \(y=x^2\). All three \(F\)'s are squarefree and nonzero at zero. The exact sign-variation counts of the ordinary Sturm chains \((F,F',-\operatorname{rem}(F,F'),\ldots)\) are:

| Type | \(V(0)\) | \(V(13/3)\) | \(V(+\infty)\) |
|---|---:|---:|---:|
| \(A\) | 4 | — | 1 |
| \(B\) | 6 | 5 | 0 |
| \(C\) | 6 | 3 | 0 |

Thus \(F_A\) has three positive roots, giving \(2\cdot3+1=7\) roots on \(R\), including the central root. Both sextics \(F_B,F_C\) have six positive roots. But above the cut \(x=\sqrt{13/3}\), the parent has **five** roots and the deletion has **three**. In the alternating order of Definition 2.2, the counts above any cut differ by at most one.

The requested negative Wronskian witness is also rational. For the positive-leading transforms \(P(x)=xF_B(x^2)\), \(Q(x)=F_C(x^2)\), at \(x=13/6\) (imaginary coordinate \(t=13/12\)),
\[
(P'Q-PQ')(13/6)
=-\frac{3440858601366070328995646925345692230625}{4738381338321616896}<0.
\]

**Reconstruction from the polytope.** For a zero-sum lattice vector, let \(M\) be its positive mass and \(L_j\) its absolute mass in part \(j\). Membership in \(sP_G\) requires \(M\le s\) and every \(L_j\le s\), since each edge vector contributes at most one to each bound. These conditions suffice: in matching positive to negative units across parts, Hall’s deficiency is \(\max(0,\max_j L_j-M)\). Only a set confined to one part can have a deficiency, since units from two distinct parts together see every negative unit. Each unmatched pair can be routed in two edges instead of one.

Consequently, with \(C_a(u,v)=[z^uw^v](1+z/(1-z)+w/(1-w))^a\), I independently checked each displayed polynomial at every integer \(s=0,\ldots,d\) by the direct count
\[
H(s)=\sum_{M=0}^{s}[z^Mw^M]\prod_{j}
\left(\sum_{\substack{u,v\ge0\\u+v\le s}} C_{a_j}(u,v)z^uw^v\right).
\]
These \(d+1\) values uniquely determine \(H\).

The increasing-size search covered all **493** multipartite types with at least two parts on 2–14 vertices. All **183** pairs through 11 vertices strictly interlaced. Off-line roots first appeared at 12 vertices; the displayed 14-vertex pair was the first failure with both polynomials entirely on \(R\), and the only such pair through 14 vertices.
