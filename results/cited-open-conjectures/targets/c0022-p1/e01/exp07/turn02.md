REPORT:

**Both families have a unique maximizer at \(i=d\) for every admissible parameter.** The exact computation confirms the hypothesis: these are controls, not counterexample candidates. This does not settle Conjecture 1.6 for other graphs.

Write \(S_i=(1-u_i(\theta_1))/(1-u_1(\theta_1))\) and \(R_i=i^2/S_i\), the score in (2). For \(H(d,q)\), a vertex at distance \(i\) differs in a specified coordinate with probability \(i/d\). Averaging a mean-zero one-coordinate eigenfunction with eigenvalue \(\theta_1=d(q-1)-q\) gives \(1-u_i=qi/[d(q-1)]\). Thus \(S_i=i\) and **\(R_i=i\)**.

For the even-dimensional unitary dual polar graph, put \(Q=s^2\) and \([j]_Q=(Q^j-1)/(Q-1)\). Its intersection numbers are \(b_i=s([d]_Q-[i]_Q)\), \(c_i=[i]_Q\). Its eigenvalues \(s[d-j]_Q-[j]_Q\) strictly decrease with \(j\), so \(\theta_1=s[d-1]_Q-1\). Substituting
\[
u_i=1-(1-\theta_1/k)\sum_{h=0}^{i-1}Q^{-h}
\]
into recurrence (7) gave symbolic residual **zero**. Hence \(S_i=\sum_{h=0}^{i-1}Q^{-h}\). The next summand \(Q^{-i}\) is strictly below the average \(S_i/i\), so \(S_i/i\) strictly decreases and \(R_i=i/(S_i/i)\) strictly increases.

As an independent check, the diameter-five layer matrices gave scores \((1,2,3,4,5)\) for \(H(5,3)\) and \((1,16/5,48/7,1024/85,6400/341)\) for the unitary graph with \(s=2\).
