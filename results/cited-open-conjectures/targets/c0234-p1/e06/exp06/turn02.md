REPORT:

**No counterexample.** The five-weight substitution attains the conjectured girth in all four cases: \(g(D(65,11))=g(D(66,11))=70\) and \(g(D(45,19))=g(D(46,19))=50\). Direct replay of equation (1) returned both endpoints to zero, with **70 distinct vertices** in each \(\mathbb F_{11}\) graph and **50** in each \(\mathbb F_{19}\) graph. Every cyclic adjacency passed and there were no backtracks, including at the join. The paper’s lower bound makes these girths exact.

| Field | \(t\) | \(u\), in block order | Effective weights, reduced in the field | Exact half-word identity |
|---|---:|---|---|---|
| \(\mathbb F_{11}\) | 2 | \((3,3,5,6,8,5,2)\) | \((2,1,10,10,10,6,5)\) | \(B+8C=7X^{35}\) |
| \(\mathbb F_{19}\) | 3 | \((13,15,6,15,10)\) | \((18,18,1,9,11)\) | \(B+6C=12X^{25}\) |

**To reconstruct either cycle**, set \(a=-2-t\) and concatenate \((a-u_i,u_i,1,t,1)\) over the listed \(u_i\) to obtain \(Z\) of length \(n\). Set \(w_1=1\), \(w_{i+1}=(Z_iw_i)^{-1}\) for \(i<n\), and \(h=Z_nw_n\). Starting from the zero edge, use the increments \(w_1,\ldots,w_n\), followed in the same order by \(w_j/h\) for odd \(j\) and \(hw_j\) for even \(j\). Increment \(l_0,r_0\) alternately, left first; hold the opposite endpoint fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after computing \(l_2\).

The same algebra explains both certificates. For \(T(z)=\left(\begin{smallmatrix}X&z\\1&0\end{smallmatrix}\right)\), exact symbolic multiplication modulo \(t^2+3t+1\) gave
\[
T(a-u)T(u)T(1)T(t)T(1)P
=P\begin{pmatrix}X^5&tu\\a-u&0\end{pmatrix},
\qquad
P=\begin{pmatrix}X&X^2+1\\1&-X^3-(1+t)X\end{pmatrix}.
\]
Thus consecutive blocks contribute cyclic matching weights \(tu_i(a-u_{i+1})\). Over \(\mathbb F_{11}\) these are \(32\) times the seed \((9,10,1,1,1,5,6)\), whose positive-order integer matching sums are \(33,231,275\); over \(\mathbb F_{19}\) the listed weights have sums \(57,551\). All vanish in their respective fields. The expanded transfer traces were exactly \(X^{35}\) and \(X^{25}\): the construction multiplies the seed half-length by five in both tests. This supports the conjecture without settling it generally.
