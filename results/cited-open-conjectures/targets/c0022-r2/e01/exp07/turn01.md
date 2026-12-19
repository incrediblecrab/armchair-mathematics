REPORT:
**No cycle is a counterexample.** For every \(C_n\), \(n\ge3\), the unique maximizing distance in (2) is \(d=\lfloor n/2\rfloor\).

Label the vertices by \(\mathbb Z/n\mathbb Z\), and let \(T\) shift by one vertex. For \(1\le i\le d\), the normalized distance matrix is
\[
\frac{A_i}{k_i}=\frac{T^i+T^{-i}}2.
\]
This includes the even antipode: when \(n=2d\), the two shifts coincide and \(k_d=1\). The Fourier modes of \(A_1=T+T^{-1}\) have eigenvalues \(2\cos(2\pi j/n)\), so \(j=1\) gives the second-largest distinct eigenvalue. On this mode, \(A_i/k_i\) has eigenvalue \(u_i(\theta_1)=\cos(2\pi i/n)\). Thus the exact objective is
\[
R_i=i^2\frac{1-u_1(\theta_1)}{1-u_i(\theta_1)}
=\left(\frac{i\sin(\pi/n)}{\sin(\pi i/n)}\right)^2.
\]

Writing \(x=\pi i/n\), \(R_i\) is a positive constant times \((x/\sin x)^2\). For \(0<x\le\pi/2\),
\[
\frac{d}{dx}\frac{x}{\sin x}
=\frac{\sin x-x\cos x}{\sin^2 x}
=\frac{\int_0^x t\sin t\,dt}{\sin^2 x}>0.
\]
Hence \(R_i<R_d\) for every \(1\le i<d\). This rules out the entire cycle family without a diameter cutoff; it does not settle the conjecture for other distance-regular graphs.
