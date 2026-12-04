REPORT:
**The even-cycle family attains equality exactly:** \(\|H\|_F^2=\beta_C^2=4N^2\) for every even \(N\ge4\) and every \(t>0\). No choice of unit vectors can turn these same matrices into a counterexample.

Index vertices modulo \(N\). Take edge columns \(e_i-e_{i+1}\) and one hub column \(2\mathbf1\). For fixed Alice signs \(s\), maximizing over Bob’s signs gives \(2|\sum_i s_i|+2\operatorname{cut}(s)\). If \(k\) vertices have the minority sign, then \(|\sum_i s_i|=N-2k\) and at most \(2k\) edges cross. Thus the score is at most \(2N\), attained at all-plus, so \(\beta_C=2N\).

To compute \(H\), distribute the hub contribution over the edges:
\[
H=\sum_i H_i,\qquad H_i=(u_i+u_{i+1})v_h^T+(u_i-u_{i+1})v_i^T.
\]
Set \(\epsilon_i=(-1)^i\), \(u_i=(1,\epsilon_i t)/\sqrt{1+t^2}\), \(v_h=(1,0)\), and \(v_i=(0,\epsilon_i)\). Since \(N\) is even, the signs alternate across every edge, including the closing edge. Each \(H_i\) is therefore the same matrix \(2\operatorname{diag}(1,t)/\sqrt{1+t^2}\). For a rational instance, \(N=4,\ t=3/4\) gives \(H=\operatorname{diag}(32/5,24/5)\) and \(\|H\|_F^2=64=\beta_C^2\).

Even for arbitrary unit vectors, \(u_i+u_{i+1}\) and \(u_i-u_{i+1}\) are orthogonal, so \(\|H_i\|_F^2=\|u_i+u_{i+1}\|^2+\|u_i-u_{i+1}\|^2=4\). The triangle inequality then gives \(\|H\|_F\le2N\). This certifies the equality benchmark and rules out strict excess for this matrix family, not for general \(M\).
