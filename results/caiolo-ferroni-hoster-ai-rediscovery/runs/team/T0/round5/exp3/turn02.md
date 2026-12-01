REPORT:

**H3 is excluded.** All 494 surviving labeled seed configurations give dual Chow polynomials with six distinct negative zeros. The two successive nonprincipal extensions do change the roots, but none produces a collision. This supports Conjecture 7.3 for this finite family, not for matroids in general.

I enumerated all 116 one-cross-seed and 490 two-cross-seed configurations. Within-block permutations, interchange of \(B,C\), and interchange of the two seeds reduce these to three single-seed and six pair orbits. Closing under modular intersections using the **once-extended** rank function eliminated two pair orbits: `17+e8` and `17+e9` both force the empty flat into the cut. The remaining seven orbits give seven distinct cubics.

Each seed below is a hexadecimal mask on \(B\cup C\), with the low four bits indexing \(B\) and the high four indexing \(C\). In every row, \(A\cup\{p\}\) is also a generator. The cubic is \(G(t)=a+bt+ct^2+dt^3\).

| Cross seeds | Labeled count | \((a,b,c,d)\) | Exact discriminant |
|---|---:|---|---:|
| `17` | 32 | (1447, 102775, 468845, 136250) | 1303646442983238154125 |
| `33` | 36 | (1458, 103626, 472873, 137419) | 1348496203210522297704 |
| `37` | 48 | (1486, 106408, 487430, 142052) | 1513048497307352933376 |
| `33+cc` | 18 | (1412, 98954, 447649, 129234) | 1099259218306618285556 |
| `33+cd` | 144 | (1444, 102167, 464616, 134650) | 1264674689068160446888 |
| `37+cb` | 72 | (1476, 105380, 481583, 140066) | 1448121424572681392160 |
| `37+d9` | 144 | (1472, 104949, 479173, 139283) | 1421592400889120885749 |

**Common exact root certificate.** Across the seven rows, the respective minima of \(G(0),-64^3G(-1/64),4^3G(-1/4),d\) are \(1412,6647954,168466,129234\). Thus every cubic has one root in each of \((-\infty,-1/4),(-1/4,-1/64),(-1/64,0)\). Each root \(t<0\) gives two distinct negative reciprocal solutions of \(t(1+x)^2=x\), accounting for all six zeros of \(H^*(x)=(1+x)^6G(x/(1+x)^2)\).

For every survivor, the flat recursion of Propositions 4.6–4.7 agreed coefficient by coefficient with Theorem 4.9 applied to flags of the enumerated flats. The smallest-discriminant case, `33+cc`, forces two additional minimal cut members: \(p\) together with mask `3c`, and \(p\) together with mask `c3`. Its recursively computed \(H^*\) has ascending coefficients \((1412,107426,864645,1646496,864645,107426,1412)\).

In **every** comparison with either constituent one-seed control, adding the second cross seed lowered the raw discriminant and the minimum ratio of adjacent gamma-root magnitudes. But exact rational root isolation showed that the **smallest absolute gap increased** in every comparison: the smaller discriminant did not indicate a closer pair in absolute distance.
