REPORT:

**H1 is ruled out for all three profiles and every nonzero rational \(z\).** Every dual Chow polynomial in this family has seven distinct negative zeros. The three-type dependence changes the polynomial, but does not produce a counterexample to Conjecture 7.3.

I enumerated all \(2^{18}\) subset ranks for each of the 39 profile-parameter cases, extracted the flats, and computed the gamma cubic \(G\) by Theorem 4.9. These cases are exhaustive: the only determinant whose vanishing can change a rank is proportional to \(s_2+zs_1s_3\). Let \(m\) count the triples in \(D^3\) for which it vanishes. The 12 exceptional ratios split into six with \(m=1\), three with \(m=2\), and three with \(m=5\); all other parameters have \(m=0\).

The exact coefficient vector of \(G\), in ascending order, was **\(g_0-mL\)** in every case:

| Type counts | Generic vector \(g_0\) | Loss \(L\) per balanced triple |
|---|---|---|
| \((2,2,2)\) | \((9715,1219502,10375076,9729866)\) | \((150,27220,275806,288304)\) |
| \((3,2,1)\) | \((8707,1077869,9137998,8559070)\) | \((113,20626,209761,220016)\) |
| \((4,1,1)\) | \((7147,879793,7473771,7022659)\) | \((76,14032,143716,151728)\) |

**Common exact root certificate:** across all 39 cases,
\[
8G(-1/2)\ge 4{,}061{,}967,\qquad
-1000G(-1/10)\ge 12{,}908{,}409.
\]
The constant and cubic coefficients are strictly positive. Thus \(G\) has one root in each of \((-\infty,-1/2)\), \((-1/2,-1/10)\), and \((-1/10,0)\). Each lifts to a negative reciprocal pair in \(H^*(x)=(1+x)^7G(x/(1+x)^2)\); the seventh root is \(-1\). The same separators hold even if \(m\) is interpolated continuously from 0 to 5.

The smallest raw and normalized discriminants both occurred at \((4,1,1)\) with \(m=5\), including \(z=-1\). There \(G\) has vector \((6767,809633,6755191,6264019)\) and integer discriminant \(12395272829913490846537428\). At \(z=-1\), an independent Möbius-chain computation by Theorem 4.1 recovered
\[
H^*(x)=6767(1+x^7)+857002(x+x^6)+10945463(x^2+x^5)+34862767(x^3+x^4).
\]
Comparing \(z=1\) with \(z=-1\) in each profile, the gamma contribution from labeled flags that never meet a proper plane in \(W\) was unchanged. The intended line-to-plane step does account for the change, but even five simultaneous balances preserve strict root separation.
