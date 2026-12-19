REPORT:

No counterexample. At \(n=21\), the order-seven orbit search is exhausted: the opposite-orientation instance falls short of its target by a factor of eight, and exactly one affine class of ten-point complements ties the conjectured bound. These are exact results for \(H=\{0,3,\ldots,18\}\)-invariant families, not upper bounds for unrestricted families.

| Instance | Exact maximum with \(H\)-invariance | Size needed to refute |
|---|---:|---:|
| \(B=3Q\cup(1-3Q)\), \(Q=\{2,4,5,6\}\) | 1,024 | 8,193 |
| All ten-point \(D=G\setminus B\) | 1,024 in one affine class; at most 176 in every other class | 1,025 |

I counted each distinct hole \(X\) once, grouping it by the \(H\)-orbit of its witness mask \(W(X)=\{t:X\subseteq D+t\}\). Two classes with representatives \(P,R\) can coexist exactly when \(P\cap(R+h)\ne\varnothing\) for every \(h\in H\), with the same test applied within each class. For opposite orientations, 169 classes passed the self-test, and no class together with its later compatible neighbors had total weight above 1,024. For ten-point \(D\), exact maximum-weight cliques covered all 1,464 affine classes, representing all 352,716 labelled complements. The unique tying class accounts for 84 labelled complements.

The tie is reproducible: take \(D=H\cup\{1,4,10\}\). Allow a hole to contain any subset of \(H\), at most one point of \(1+H\), and nothing else. This gives exactly \(2^7(1+7)=1,024\) holes. Any pair’s union fits in one \(D+h\): every pair of points in \(1+H\) lies in a translate of \(\{1,4,10\}=1+3\{0,1,3\}\), since the differences of \(\{0,1,3\}\) cover \(\mathbb Z_7\). The same construction attains 1,024 in the opposite-orientation instance using \(2+H\) as the free layer and \(H\) as the single-point layer. Neither construction exceeds \(2^{|D|}\); the general conjecture remains unresolved here.
