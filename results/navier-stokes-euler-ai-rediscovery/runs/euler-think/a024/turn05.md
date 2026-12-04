REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`: `local_euler_chord_pressure_balance` and `euler_chord_common_majorant`.

For two material paths, let \(Y,W,G\) be their differences in position, velocity, and pressure gradient, respectively. Set \(s=T-t\), \(c=\beta(\beta+1)\), and \(F=s^{2\beta}(c|Y|^2+s^2|W|^2)\). The first lemma proves the exact balance
\[
F(b)+2(\beta+1)\int_a^b s^{2\beta-1}|sW-\beta Y|^2\,dt
=F(a)-2\int_a^b s^{2\beta}\langle W,s^2G+cY\rangle\,dt .
\]
For \(0<\beta<1\), the second lemma shows that if the right side is at most \(cA^2|Y(a)|^2\), uniformly over all particle pairs and \(a\le b<T\), then every pair satisfies \(|Y(b)|\le M(b)|Y(a)|\) with the **same** \(M(t)=A(T-t)^{-\beta}\). Its integral up to any \(b<T\) is at most \(A(T-a)^{1-\beta}/(1-\beta)\).

**Remaining gap:** The uniform work bound is a hypothesis, not a consequence proved from Euler. Since \(Y'=W\), integration by parts handles the \(cY\) term. A sufficient next target on a smooth branch with Lipschitz velocity at \(a\) is to bound
\[
-2\int_a^b s^{2\beta+2}\langle W,G\rangle\,dt \le C|Y(a)|^2
\]
independently of the pair and of \(b\uparrow T\). Writing \(G\) as the pressure Hessian integrated along the chord preserves the sign in this estimate. If obtained, the common bound could be passed to the flow derivative in the initial vorticity direction and used with the Cauchy vorticity formula for continuation.
