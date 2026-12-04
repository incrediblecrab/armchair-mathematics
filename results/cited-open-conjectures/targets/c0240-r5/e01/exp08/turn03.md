REPORT:

**No counterexample: the seven-cluster construction cannot beat \(2^{-|B|}\) for any \(n\).** The exact search found no win among 926 shapes of \(D\) up to rotation and reflection for \(4\le n\le14\). A longest-window bound rules out the construction for all \(n\), even without limiting the number of clusters.

Write \(N=|\mathcal F|\), \(k=|D|\), and \(L=\max_i L_i\). A win requires \(N>2^k\). If \(L=1\), fix one allowed omission point \(a\). Every other allowed point lies in \(a+(D-D)\), so \(N\le 1+|D-D|\le k(k-1)+2\le2^k\). The Fano example \(n=7,\ D=\{0,1,3\}\) ties exactly: \(D-D=\mathbb Z_7\), so the empty omission and all seven singletons are valid. For \(k\ge4\), the best possible ratio is \(7/8\), attained at \(n=13,\ D=\{0,2,5,6\}\) by allowing every singleton.

If \(L\ge2\), fix one allowed length-\(L\) window as an anchor. Write the lengths of the \(m\) components of \(D\) of length at least \(L\) as \(L+u_i\), and the shorter lengths as \(s_j\). Put \(u=\sum_i u_i\), \(X=2^L\), \(Y_j=2^{s_j}\), and \(A=(m-1)(X-1)+\sum_j(Y_j-1)\). Exactly \(m+u\) shifts of \(D\) contain the anchor, and each other allowed window must lie in one of those shifts. Counting the anchor’s \(X\) subsets only once gives
\[
N\le X+(m+u)(A+uX/2)\le 2^u(X+mA).
\]
Here each extra position in a long component contributes at most \(X/2\) omissions, counted by their last point. The second inequality follows by expanding in \(1,u,\binom u2\): each coefficient is at most \(X+mA\).

Dividing by \(2^k=2^uX^m\prod_jY_j\), exact polynomial comparison gave **\(N/2^k\le5/8\) for two components and \(\le3/8\) for three**. The \(5/8\) bound is sharp: in \(\mathbb Z_9\), take \(D=\{0,1,3,4\}\) and allow all omissions inside any of \(\{0,1\},\{3,4\},\{6,7\}\). Any two distinct windows unite to a translate of \(D\), and the count is exactly \(1+6+3=10\) against a target of \(16\). Thus moving the windows cannot improve the Fano tie; this does not settle the conjecture for other families.
