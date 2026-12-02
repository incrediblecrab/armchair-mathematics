**The proposed \(A_6\) nonagon family cannot produce a parity gap in a full wing slice, for any powers \(a,b,c\).** A dip between *positive* coefficients is still possible. I do not have an exact counterexample to seed independence, and I do not know a prior theorem that settles it. For a counterexample, only the failing seed needs a nontrivial certificate: in a cluster containing \(M\), its expansion is a single monomial and has both properties.

**1. Nonagon: an exact multinomial reduction.** Write \((a_0,a_1,a_2)=(a,b,c)\) and set
\[
s_i=\frac{x_{i+2}(1+x_i)}{x_{i+1}y_i}.
\]
The supplied Ptolemy formula factors as \(D_i=x_i^{-1}(1+s_i+s_i s_{i+1})\). Thus, treating the \(s_i\) as formal variables in \(P=\prod_i(1+s_i+s_is_{i+1})^{a_i}\), the **full** Laurent coefficient is
\[
[x^\alpha y^{-m}]M=[s^m]P\,
\prod_i\binom{m_i}{\alpha_i+a_i-m_{i+1}+m_{i-1}}.
\]
Here \(m_i\ge0\), indices are cyclic, and out-of-range binomials vanish. This includes the single-wing repairs, not just the paired moves.

To see why no internal zero survives, fix \(m_1=u,m_2=v\) and write \(s_0=z\). Direct binomial expansion gives
\[
[s_1^u s_2^v]P
=\sum_{i,k}
\binom ai\binom b{u-i}\binom ck\binom{u-i}{v-k}
z^i(1+z)^{a-i+k},
\]
summing over feasible indices. Every nonzero summand has support \([i,a+k]\), **containing \(a\)**. Their union is therefore an integer interval. Each of the three remaining binomial factors in the full coefficient also restricts \(m_0\) to an interval, so their intersection cannot open a hole. Cyclic rotation covers every wing. This leaves a sharper test: scan the displayed coefficients for a negative adjacent minor rather than searching for missing parity classes.

**2. Decagon: use the polygon fan formula as an independent check on both divisions.** The relevant classical construction is the type-\(A\) polygon model in Fomin–Zelevinsky, *Cluster algebras II: Finite type classification* (2003). With \(f_i=p(0,i)\), iterated Ptolemy gives
\[
p(i,j)=f_i f_j\sum_{k=i}^{j-1}(f_kf_{k+1})^{-1}.
\]
In the proposed decagon, put \(A=(1+x_2^{-1})/x_1\) and \(B=(1+x_6^{-1})/x_7\). Pairing the fan summands adjacent to each flip gives all four factors directly in the **new** seed:
\[
\begin{aligned}
p(1,9)&=A+B+\frac{u}{x_2x_4}+\frac{v}{x_4x_6},\\
p(1,4)&=x_2^{-1}+A(x_2+x_4)/u,\\
p(4,6)&=\big((x_2+x_4)/u+(x_4+x_6)/v\big)/x_4,\\
p(6,9)&=x_6^{-1}+B(x_4+x_6)/v.
\end{aligned}
\]
These positive formulas give a subtraction-free check of any suspect quotient triple: extract the same three coefficients from their powered product. No assumption about preservation of log-concavity under division is needed.

**3. Large powers: combine snake-graph matchings with an exact monomial substitution.** Musiker–Schiffler–Williams, *Positivity for cluster algebras from surfaces* (2011), gives a matching expansion usable for each diagonal of \(N\): set coefficient and boundary weights to one, retain the crossing-monomial denominator, and count matchings of equal Laurent weight with multiplicity. For the proposed seed, \(d=(1,-1,1,-1,0,0)\). When testing \(j\ne1\), substitute
\[
x_1=t\,x_2x_4/x_3
\]
in that matching expansion. Since \(x^d=t\), choosing representatives with \(\beta_1=0\) makes the coefficient at the surviving monomial \(x^{\beta+qe_j}\) exactly \(H_q(t)\). For \(j=1\), eliminate another coordinate with \(d_k=\pm1\). This computes the tilted slices at rational \(t\) without forming \(z^r\) or enumerating cosets separately. A negative tilted minor would identify where to look; only the finite binomial sum at an explicit \(r\) would certify failure.
