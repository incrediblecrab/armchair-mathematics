REPORT:

Neither family can produce a counterexample. For every prime \(5\le p\le127\), I enumerated all pairwise directions for every admissible parameter: **843 reflected sets and 1,686 cyclic sets**. Every set had \(p\) distinct points and a nonzero affine determinant. The horizontal and cross-layer direction counts separately agreed with the proposed formulas in all 2,529 cases.

The exact minima extend to **all** primes \(p\ge5\). Writing \(m=(p+1)/2\):

| Family | Minimum directions \(D\) | Attaining parameter |
|---|---:|---|
| Reflected, \(p=5\) | \(8\) | \(k=2\) |
| Reflected, \(p\ge7\) | \(2p-1\) | \(k=1\) |
| Cyclic | \(m^2-(m-2)\lfloor m/2\rfloor\) | \(\lambda=-1\) |

For the **reflected family**, the horizontal slopes are the residues of \(1,\ldots,2r-3\). A cross-layer difference records \(a+b\) and \(a^2+b^2\) up to sign, hence determines \(ab\) and the unordered pair \(\{a,b\}\). Exactly \(\binom{k}{2}\) swaps are counted twice. Thus \(D=\min(p,2r-3)+rk-\binom{k}{2}\), a concave function of \(k\); comparing its two endpoints gives the table.

For the **cyclic family**, a horizontal chord \(a-b\) has direction key \((a-b)^{p-1}=-1/(ab)\), giving exactly \(m\) horizontal directions. Equal cross-layer coset keys imply equal norms
\[
N(\lambda-r)=\lambda^2+1-\lambda(r+r^{-1}),
\]
so only distinct inverse pairs \(r,r^{-1}\) can merge. Let \(q\) count merged pairs and \(v=\mathbf1_{\lambda\in H}\). Then \(B=m-v-q\) and \(E=m-v-2q\), reducing the proposed count to \(D=m^2-(m-2)(q+v)\). At \(\lambda=-1\), every distinct inverse pair merges because \((-1-r)/(-1-r^{-1})=r\in H\), giving \(q+v=\lfloor m/2\rfloor\). No parameter does better: for even \(m\), two elements are self-inverse; for odd \(m\), only \(\lambda=1\) can give \(v=1\), and then the ratio is \(-r\notin H\), so \(q=0\).

**Closest explicit control:** at \(p=5,k=2\), the reflected layers are \(\{(0,0),(1,1),(2,4)\}\) at height zero and \(\{(0,0),(4,4)\}\) at height one. The base triple and first top point have determinant \(2\bmod5\). The horizontal slopes are \(1,2,3\); the cross-layer directions, normalized to last coordinate one, have first two coordinates \((0,0),(2,0),(3,1),(3,3),(4,4)\). That certifies **8 directions**, against the conjectured lower bound of 6.

Both controls support the conjecture, with a linear minimum in the reflected family and a quadratic minimum in the cyclic family. They do not settle it for arbitrary nonplanar sets.
