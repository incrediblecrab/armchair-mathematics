REPORT:

**The margin-cover hypothesis holds for the entire 17-cell slice.** At \(q=16,\ k=r=6\), every \(5\times5\) cap matrix with 17 positive entries, total 186, entries at most 15, and \(\sum_{ij}\lfloor M_{ij}/4\rfloor=35\) admits an indexed 96-term zero sum. The exact search covered all **1,081,575 labeled supports**, with **3,581,206,563,268 cap assignments per support**. This rules out the slice as a source of counterexamples; it does not settle Conjecture 1.1.

**Cover certificate.** In the stated order of \(A\), form the explicit one-side bank
\[
\mathcal U=\left\{u\in\{0,8,16,24,32,40,48\}^5:
\sum_i u_i=96,\quad u\bmod16\in\{(0,0,0,0,0),(8,8,8,8,0)\}\right\}.
\]
It has 184 margins. Of the \(184^2=33,856\) ordered pairs, the search used **20,628 pairs in 80 symmetry templates**. For each of the 128 support orbits, it tracked all placements of the distinguished \(111\) row and column. Writing \(M=15\mathbf1_S-4E-D\) gives \(\sum E=16\) and \(\sum D=5\). The search branched on integer rectangle sums of \(E\), accepting a pair only when, for **every** completion in the branch,
\[
R(I)+C(J)\le 96+M(I,J)\qquad\text{for all row sets \(I\) and column sets \(J\)}.
\]
Every branch closed. These are precisely the integral-flow cuts: a successful pair gives an integer \(0\le X\le M\) with the prescribed margins, and hence a zero-sum subsequence.

For example, one matrix that survived an earlier, smaller bank has the following exact positive certificate:
\[
M=\begin{pmatrix}
12&13&0&11&0\\15&15&15&7&0\\11&7&0&0&7\\15&15&15&0&11\\3&0&11&3&0
\end{pmatrix},\qquad
X=\begin{pmatrix}
0&0&0&0&0\\8&2&0&6&0\\2&7&0&0&7\\11&15&13&0&9\\3&0&11&2&0
\end{pmatrix}.
\]
Here \(|X|=96\), its ordinary coordinate sum is \((80,80,48,48,48,64)\), and this profile alone contributes \(\prod_{ij}\binom{M_{ij}}{X_{ij}}=\mathbf{6,151,832,108,296,875}\) indexed choices. That is a lower bound on \(N_{96}(M)\), not the full count.

**Reuse beyond 17 cells was promising but not exhaustive.** At the same quarter-cap sum 35, the frozen bank covered every cap assignment on **83,700 of 480,700** labeled 18-cell supports. It also covered every 21-cell matrix with minimum positive cap at least 7, and every 22–25-cell matrix with minimum positive cap at least 6. No tested matrix yielded a certificate of \(N_{96}=0\).
