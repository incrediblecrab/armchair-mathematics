REPORT:

**No counterexample.** All 20 requested specializations have 11 distinct, strictly negative dual Chow roots. An exact sign certificate also rules out all four corners for **every** block-size vector \(n\ge(5,5,5,6)\) coordinatewise. This excludes the proposed family, not a counterexample elsewhere.

**The interaction is genuine.** At the seed, turning on \(\delta\) changes \(H^*(0)\) from \(165586\) to \(164191\) at \(b=1\), and from \(150050\) to \(149195\) at \(b=2\). The mixed difference is therefore \((-855)-(-1395)=540\). Doubling blocks 1 through 4 separately gives mixed differences \(42840,42840,2430,1080\), respectively. Despite that variation, every tested gamma polynomial has squarefree degree five and Sturm variations \((5,0,0)\) at \((-\infty,0,+\infty)\).

**Uniform root certificate.** Write \(H^*(x)=(1+x)^{11}G(x/(1+x)^2)\). For all four corners and all the block sizes above, the exact signs are
\[
\begin{array}{c|rrrrrr}
y&0&-1/512&-1/32&-1/8&-1/2&-2\\ \hline
\operatorname{sgn}G(y)&+&-&+&-&+&-
\end{array}
\]
The five disjoint intervals each contain a root, exhausting the degree of \(G\). Each root \(y<0\) gives two distinct negative reciprocal roots of \(H^*\), since \(x+1/x=1/y-2<-2\). The eleventh root is \(-1\).

To compute the certificate, I grouped flats by block counts. For a fixed flat of type \(c\), a lower flat type \(z\) has multiplicity \(\prod_i\binom{c_i}{z_i}\). Starting with \(F_{\hat0}=1\), Propositions 4.6–4.7 give each lower flat of rank gap \(d\) weight \((-1)^{d+1}(1+\cdots+x^d)F_z\); at the top use \(1+\cdots+x^{d-1}\) instead to obtain \(H^*\). For the unbounded-size check, a flat coordinate is either below \(s_i\) or the entire block, where \(s=(5,5,5,6)\). Expanding each sign-adjusted probe value in the basis \(\prod_i\binom{n_i-s_i}{\ell_i}\) gave **no negative coefficients** and a strictly positive \(\ell=0\) coefficient. Thus the common separators hold beyond the sampled sizes: the defect changes the polynomial but does not destroy real-rootedness in this family.
