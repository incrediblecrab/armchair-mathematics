REPORT:

**All 38,988 parameter choices fail.** The single join \(L_{12}\) already contains at least **18 distinct forced off-base points** in every case. It can contain only 16: two of its 18 selected points are its base endpoints.

Label the second base point with parameter \(cj^e\) by \(j\), and let \(L_{ij}\) join first-base point \(i\) to second-base point \(j\). I intersected \(L_{12}\) with the 272 joins \(L_{hl}\) satisfying \(h\ne l,\ h\ne1,\ l\ne2,\ (h,l)\ne(2,1)\). None shares a base endpoint with \(L_{12}\), and none is its antipode \(L_{21}\), so every intersection must be selected. I solved for finite intersections over \(\mathbb F_{19}\), counted parallel joins at the single point at infinity of \(L_{12}\), and counted each distinct point once.

| Base parameters | Choices | Minimum forced points | Maximum forced points |
|---|---:|---:|---:|
| \(a=b=0\) | 108 | 18 | 18 |
| \(a=0,\ b\ne0\) | 1,944 | 169 | 218 |
| \(a\ne0,\ b=0\) | 1,944 | 178 | 270 |
| \(a\ne0,\ b\ne0\) | 34,992 | 175 | 217 |

The minimum has a short certificate. Take \((a,b,c,e)=(0,0,1,1)\) and write \(z=x-1\) on \(L_{12}\). Its intersection with \(L_{hl}\) satisfies \((l-h-1)z=1-h\), with parallel lines meeting at infinity. The joins \(L_{2,l}\) for \(3\le l\le18\) give infinity and \(z=-1/d\) for \(d=1,\ldots,15\). The joins \(L_{3,17}\) and \(L_{4,18}\) give \(z=-1/16\) and \(-1/17\). These are 18 distinct points, none a base endpoint.

The specified Hall-plane family is therefore excluded. This gives no counterexample to Payne’s conjecture and does not exclude other embeddings at \(s=17\).
