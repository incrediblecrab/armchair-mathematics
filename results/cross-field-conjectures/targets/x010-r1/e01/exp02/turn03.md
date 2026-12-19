REPORT:

**All 16 enlargements satisfy \(L_S(P,32/7)=s_W(P,32/7)=1\).** The hypothesis is dead on the proposed grid: in every case the moment witness itself admits nonnegative rational conductances on dictionary sites.

For the upper bound, force balance gives \(E[uv]=0\), and the polygon lies in \(|n\cdot x|\le1\). Hence
\[
\min(A,B)\le \frac{9A+16B}{25}=E[(n\cdot x)^2]\le1.
\]
Exact enumeration of Definition 8.1, including every vertex–side leaf root, gave respectively **10, 8, and 6 contact sites** as \(b+c=0,1,2\). In every case six were rational, and only those six were needed.

**Reproducible certificate for all 16 cases.** Write \(x=s(n+\tau m)\), with \(s=\pm1\). Take \((L,R)=(1+a,1+b)\) on the plus line and \((1+d,1+c)\) on the minus line. On each line use the two vertices \(\tau=-L,R\) and the axis crossing \(z=3/4\). Give the line mass \(1/2\). Its conditional law is the mixture of the mean-zero laws on \(\{-L,z\}\) and \(\{-L,R\}\), with weight
\[
w=\frac{1-Lz}{L(R-z)}
\]
on the latter. The two variances are \(Lz\) and \(LR\), so the mixture has variance one. The resulting physical moments are \(A=B=1\).

For each site \(i\) of mass \(p_i>0\), its normal force equation prescribes total cross-line conductance \(g_i=p_i(23+12\tau_i)/14\). Both lines have total \(23/28\). Match these budgets greedily, in **increasing** \(\tau\) on the plus line and **decreasing** \(\tau\) on the minus line, assigning the smaller remaining budget at each step. After these cross-line edges, the remaining signed tangential demand at \(i\) is
\[
f_i=\frac{p_i(12+16\tau_i)}7-\sum_{j\text{ opposite}}J_{ij}(\tau_i+\tau_j).
\]
On each line, now sorted in increasing \(\tau\), assign the adjacent edge \(i,i+1\) conductance \(-\sum_{k\le i}f_k/(\tau_{i+1}-\tau_i)\). Across all 16 cases, the **smallest proper-prefix numerator was \(41/1820>0\)**. Each line’s total residual was zero, and direct rational substitution verified both components of (2.1) at every occupied site. Thus even when enlargement removes original square vertices from the dictionary, redistribution preserves force balance as well as both moments.
