REPORT:

**No counterexample: the proposed \(A_9\) search cannot produce one, for any nonnegative \((m_0,m_1,m_2)\).** In the specified dodecagon seed, every coordinate slice of \(M=p_{15}^{m_0}p_{59}^{m_1}p_{91}^{m_2}\) is log-concave with interval support, hence unimodal. In a seed containing the triangle \((1,5,9)\), the same \(M\) is a single monomial. This settles the proposed comparison, not Question 8.2 for arbitrary seeds.

**Exact computation.** Across 361 exponent triples, the search found 35,674 nonempty \(W\)-diagonals, with no gaps and no failures among 182,844 interior log-concavity tests with positive neighbors. For every \(m\in\{0,1,2\}^3\), direct Ptolemy expansion agreed coefficient-for-coefficient with the fiber formula on all 40,332 nonzero \(D_0\)-slices, including 26,514 with \(v_0>0\).

A small reproducible mixed slice is \(m=(1,1,1)\), \(d=(0,0,0)\), \(v=(1,1,1)\), \(s_1=s_2=-1\). Fix all \(C_i\)-exponents to \(0\), all \(L_i\)-exponents to \(-1\), and vary only the \(D_0\)-exponent \(q\). The raw diagonal is \(W(t,t,t)=(1,4,1)\) for \(t=0,1,2\). The arm weights leave contributions \(4\binom{1}{q+1}+8\binom{1}{q+2}\), so the slice is exactly **\((8,12,4)\) at \(q=-2,-1,0\)** and zero elsewhere.

**Why larger powers cannot reverse the result.** The key is that each raw \(W\)-diagonal is itself log-concave with interval support. To see this, substitute
\[
z_0=Y_1/Y_0,\qquad z_1=Y_2/Y_1,\qquad z_2=xY_0/Y_2.
\]
After multiplication by \(Y^m\), fixing the exponent \(k_i=m_i+u_{i-1}-u_i\) fixes precisely a \((1,1,1)\)-diagonal, with \(x\)-exponent \(u_2\). Its generating polynomial is
\[
H_k(x)=[Y^k]\prod_{i=0}^2
\left(\sum_{j\ge i}Y_j+x\sum_{j<i}Y_j\right)^{m_i},
\qquad 0\le j\le2.
\]
Label \(k_j\) columns of class \(j\) and take \(m_i\) rows of class \(i\). Then \(H=(\prod_j k_j!)H_k\) counts permutations by their number of **hits**: matches to a column of class \(j<i\).

Here is a real-rootedness argument for this count. Put \(N=\sum_i m_i>0\), order the rows by class, and let \(b_r\) be the number of hit columns of row \(r\), indexed from zero. The hit sets are nested. Writing \(a_r=b_r-r\), one has
\[
\sum_{s\ge0}\prod_r(s+a_r)x^s
=\frac{x^NH(1/x)}{(1-x)^{N+1}}.
\]
Indeed, if \(R_j\) counts placements of \(j\) nonattacking hits, adding \(s\) unrestricted columns gives \(\prod_r(s+a_r)=\sum_j R_j s^{\underline{N-j}}\). By Vandermonde, the latter also equals \(\sum_\pi\binom{s+h(\pi)}N\), where \(h(\pi)\) counts hits. Summing in \(s\) gives the identity.

The distinct \(a_r\) form an integer interval \([A,B]\): they start at or above \(0\), end at or below \(1\), and never decrease by more than one. Set \(\ell=B-A+1\), \(e=1-A\). Taking one factor \(s+a\) for each distinct \(a\) gives the series \(\ell!x^e/(1-x)^{\ell+1}\). Each repeated factor then applies \(x\,d/dx+a\). On a current series \(x^eP(x)/(1-x)^{n+1}\), this replaces \(P\) by
\[
Q=(c+(n+1-c)x)P+x(1-x)P',\qquad c=a+e\in[1,\ell].
\]
Starting from constant \(P=\ell!\), this preserves simple negative roots and raises the degree by one: \(Q\) has positive constant and leading coefficients since \(\deg P=n-\ell\), and at every root \(\rho\) of \(P\), \(Q(\rho)=\rho(1-\rho)P'(\rho)\). These signs put one root in each intervening interval and one on either side, all below zero. Thus the raw diagonal, up to shift and reversal, has a real-negative-rooted generating polynomial and therefore log-concave coefficients with interval support. The case \(N=0\) is immediate.

Finally, in the proposed fiber formula, remove just the factor \(\binom{v_0}{t+q}\) and call the remaining summand \(B_t\). It is the pointwise product of the raw diagonal and binomial sequences that are each log-concave in \(t\) with interval support. The actual slice
\[
a_q=\sum_t B_t\binom{v_0}{t+q}
\]
is therefore a convolution of the reversed \(B_t\) with a binomial row. It preserves both properties, including for mixed fibers. Cyclic symmetry covers \(D_1,D_2\); every \(C_i\)- or \(L_i\)-slice has at most one nonzero entry because the sum of all six \(C,L\) exponents is fixed at \(-N\).
