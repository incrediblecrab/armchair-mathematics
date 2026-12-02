REPORT:

**No projective geometry is a counterexample.** The exact sweep certified \(r-1\) distinct negative zeros for \(\mathrm{PG}(r-1,q)\) at every rank \(1\le r\le48\) and every prime power \(q\). The word recurrence tested in the final experiment also gives an all-rank proof of real-rootedness for this family. This rules out the proposed search direction, not counterexamples among other matroids.

**Exact certificate.** At \((r,q)=(5,2)\), the signed-kernel recurrence gives
\[
H_5(x)=1024x^4+7968x^3+14788x^2+7968x+1024.
\]
Its square-free part has degree \(4\). Its Sturm signs are \((+,-,+,-,+)\) at \(-\infty\) and \((+,+,+,+,+)\) at \(0\), giving \(4-0=4\) distinct negative zeros. Through rank \(16\), the exact rescaled gamma resultants had no zeros for \(q\ge2\). For ranks \(17\)–\(48\), rational sign separators certified a large-field tail at each rank, and exact sign tests covered all \(10{,}078\) remaining rank–field pairs.

**Why the result extends to every rank.** Write \([j]_q=(q^j-1)/(q-1)\) and \([n]_q!=\prod_{j=1}^n[j]_q\). A rank-\(j\) subspace interval has characteristic polynomial \(\prod_{i=0}^{j-1}(x-q^i)\), so signed reversal and division by \(x-1\) give \(C_j(x)=\prod_{i=1}^{j-1}(q^ix-1)\). Grouping incidence convolution by subspace dimension therefore gives
\[
\left(\sum_{n\ge0}\frac{H_n(x)}{[n]_q!}t^n\right)^{-1}
=1-\sum_{j\ge1}\frac{C_j(x)}{[j]_q!}t^j,\qquad H_0=1.
\]

Put \(s=1/q\) and give letter \(i\ge1\) weight \(p_i=(1-s)s^{i-1}\). In a word, weight each rise by \(x\), each fall by \(1\), and each tie by \(1+x\). For the first \(m\) letters let \(W_m(t)\) count words by length, including the empty word. Let \(F_i\) count words ending in \(i\), and put \(P_i=\sum_{j\le i}F_j\). Appending \(i\) gives
\[
(1-xp_it)F_i=p_it\bigl(W_m-(1-x)P_{i-1}\bigr).
\]
Thus \(W_m-(1-x)P_i\) is obtained from \(W_m-(1-x)P_{i-1}\) by multiplication by \((1-p_it)/(1-xp_it)\). Since \(P_m=W_m-1\), this gives
\[
W_m=\frac{1-x}{B_m-x},\qquad B_m=\prod_{i=1}^m\frac{1-p_it}{1-xp_it}.
\]
In the limit, \(B(t)=\frac{1-(1-s)t}{1-x(1-s)t}B(st)\). Its coefficients satisfy \(b_0=1\) and \([j]_q b_j=(q^{j-1}x-1)b_{j-1}\). Hence \(b_j=(x-1)C_j/[j]_q!\) for \(j\ge1\). Comparing with the kernel identity proves that the length-\(n\) word polynomial is exactly \(H_n/[n]_q!\).

It remains to see why these word polynomials are real-rooted. Fix \(z\) in the upper half-plane and let \(\phi=\arg z\). For a finite alphabet, the ending-letter polynomials \(f_i\) at each length, evaluated at \(z\), have ordered arguments
\[
\theta_1\le\cdots\le\theta_m\le\theta_1+\phi.
\]
At length one this holds because \(f_i=p_i>0\). For the induction, the new state at \(i\), apart from its positive factor \(p_i\), is
\[
g_i=z\sum_{j\le i}f_j+\sum_{j\ge i}f_j.
\]
Its summands have arguments in \([\theta_i,\theta_i+\phi]\), so it is nonzero. For adjacent states, the common sum \(A=g_i-f_i=g_{i+1}-zf_{i+1}\) has argument in \([\theta_{i+1},\theta_i+\phi]\). Thus \(\arg g_i\le\arg A\le\arg g_{i+1}\). Finally, with \(S=\sum_j f_j\), the identities \(g_1=S+zf_1\) and \(g_m=zS+f_m\) give \(\arg g_1\ge\arg S\) and \(\arg g_m\le\arg S+\phi\). This preserves the claimed spread.

The total at each length consequently cannot vanish in the upper half-plane. Its coefficients are real, so every finite-alphabet word polynomial is real-rooted. At fixed length the coefficients converge as \(m\to\infty\), since \(\sum_i p_i=1\). Real-rootedness is closed under this limit, and the limit has nonnegative coefficients and positive constant term. Thus **every zero of \(H_n\) is strictly negative**.
