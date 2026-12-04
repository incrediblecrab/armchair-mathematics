REPORT:

For the reflection-symmetric ring jet, I obtained the coefficient bound
\[
\sum_{i+j=m}|a_{ij}|\le B L^m(m-2)!\qquad(m\ge3).
\]
I also found an obstruction to removing the factorial by the proposed absolute majorant: **even after combining the signed angular constant terms, the multiplier from the immediately preceding harmonic coefficient is asymptotic to \(461m/216\)**. This is a lower bound on the growth of that majorant, not on the coefficients themselves. Neither `answer_P` nor `answer_notP` is proved.

**The two coefficient equations.** In the specified \(x=s-\tfrac12,\ y=z\) coordinates, the core PDE becomes
\[
\Delta h+2x h_{xx}=\tfrac52-5x-25h.
\]
Write \(h=\sum_{m\ge2}h_m\) in homogeneous parts, \(h_2=x^2/4+y^2\). Let \(\langle\cdot\rangle\) mean evaluation at \((x,y)=(2\cos\theta,\sin\theta)\) followed by angular averaging. Set \(S(s)=\sum_{j\ge3}h_j s^{j-2}\). On each ray the level radius satisfies \(R=q(1+S(R))^{-1/2}\), where \(q^2=c\). The ordinary and weighted areas, divided by \(2\pi\) in these coordinates, are respectively
\[
\langle R^2\rangle=q^2,\qquad
\left\langle 2\int_0^R\frac{s\,ds}{1+2xs}\right\rangle
=-\tfrac15\log(1-5q^2).
\]
Lagrange inversion at order \(q^{2n}\) gives \(\tfrac1n[s^{2n-2}](1+S)^{-n}\) inside the ordinary average, and the same expression with the extra factor \((1+2xs)^{-1}\) inside coefficient extraction for the weighted average. Subtracting the ordinary equation from the weighted one uses \((1+2xs)^{-1}-1=-2xs/(1+2xs)\). Thus, with \(d=m-2,\ \epsilon=m\bmod 2,\ n=\lceil m/2\rceil\), the equation determining \(h_m\) is
\[
[s^d]\left\langle
 x^\epsilon(1+2xs)^{-\epsilon}(1+S(s))^{-n}
\right\rangle
=\begin{cases}0& m\text{ even},\\-5^{n-1}/2&m\text{ odd}.\end{cases} \tag{1}
\]

Put \(w=x+iy,\ U_m=\operatorname{Re}(w^m)\). Use the particular inverse of \(\Delta\) that sends \(w^a\bar w^b\) to \(w^{a+1}\bar w^{b+1}/[4(a+1)(b+1)]\). Then \(h_m=Q_m+A_m U_m\), where \(Q_m\) is the particular solution and evenness in \(y\) leaves just the one harmonic coefficient \(A_m\). Its divisor in (1), apart from \(-n\), is \(J_m=\langle x^\epsilon U_m\rangle>0\).

**Signed one-step multiplier.** The first odd equation gives \(\langle xh_3\rangle=-3/4\), since \(4\langle x^2\rangle+4\langle xh_3\rangle=5\). Together with \(\Delta h_3=-6x\), using \(\langle x^4\rangle=6,\ \langle x^2y^2\rangle=1/2\), this gives
\[
h_3=x^3/6-7xy^2/2.
\]
For \(m\ge5\), hold all coefficients through degree \(m-2\) fixed. The coefficient of \(A_{m-1}\) in \(Q_m\) is
\[
T_m=-\tfrac{m-2}{4}\operatorname{Re}(w^{m-1}\bar w)
     -\tfrac{m-1}{8}\operatorname{Re}(w^{m-2}\bar w^2),
\]
by applying the particular inverse to \(-2x\partial_{xx}U_{m-1}\). The dependence of \(A_m\) on \(A_{m-1}\) is affine. Its slope \(b_m\) satisfies the exact identity
\[
J_m b_m=(n+1)\langle x^\epsilon h_3 U_{m-1}\rangle
       +2\epsilon\langle x^{\epsilon+1}U_{m-1}\rangle
       -\langle x^\epsilon T_m\rangle. \tag{2}
\]
Indeed, \(h_{m-1}\) enters \(S\) at degree \(d-1\). Its only direct partners at the missing degree one are \(h_3s\) in the binomial expansion and, for odd \(m\), \(-2xs\) in the weight. The last term of (2) accounts for its indirect contribution through the PDE.

To evaluate (2), put \(\lambda=\sqrt3,\ z=e^{i\theta}/\sqrt3\). On this contour \(w=\lambda\cos\theta\); at \(\theta=0\) one has
\[
w_*=\lambda,\quad \bar w_*=5/\lambda,\quad x_*=4/\lambda,\quad
y_*=i/\lambda,\quad h_{3,*}=74/(9\lambda).
\]
Here \(\bar w\) denotes the Laurent polynomial \((z+3z^{-1})/2\), not conjugation on the displaced contour. In each real-part average one can take just the displayed complex monomial: inversion \(z\mapsto z^{-1}\) interchanges it with its conjugate partner and preserves the constant term.

For a fixed Laurent factor \(G\) with \(w^{m-j}G\) of even total parity, its average divided by \(\lambda^{m-j}\langle|\cos\theta|^m\rangle_\theta\) tends to \(G(1/\sqrt3)\) for fixed \(j\). Indeed, normalized \(|\cos\theta|^{m-j}\) concentrates equally at \(0,\pi\); parity makes the two signed contributions equal, and the ratio of the absolute cosine moments of orders \(m-j\) and \(m\) tends to one by the Wallis formula. Applying this also to \(J_m\), (2) yields
\[
\lim_{m\to\infty}\frac{b_m}{m}
=\frac{h_{3,*}}{2\lambda}
 +\frac14\frac{\bar w_*}{\lambda}
 +\frac18\left(\frac{\bar w_*}{\lambda}\right)^2
=\frac{37}{27}+\frac5{12}+\frac{25}{72}
=\frac{461}{216}.
\]
Consequently any positive majorant that pays \(|b_m|M_{m-1}\) separately from the older-order remainder must grow at least factorially up to an exponential factor: eventually \(M_m\ge c m M_{m-1}\) for some \(c>0\). This obstruction already includes the cancellations among all three terms in (2).

**Factorial upper bound.** For a homogeneous polynomial \(H=\sum c_{pq}w^p\bar w^q\), use
\[
N(H)=\sum |c_{pq}|\kappa^{\min(p,q)},\qquad \kappa=5/3.
\]
For \(p\ge q\), retaining the cosine factor on the displaced contour gives
\[
|\langle w^p\bar w^q\rangle|
 \le \lambda^{p+q}\kappa^q\langle|\cos\theta|^p\rangle_\theta
 \le C\lambda^{p+q}\kappa^q/\sqrt{p+q+1}.
\]
For \(q>p\) use inversion. The square-root gain matters: it cancels the loss from dividing by \(J_m\), since the given exact binomial formulas give \(J_m\asymp\lambda^{m+\epsilon}/\sqrt{m+1}\).

The PDE gives
\[
N(Q_m)\le C\big(mN(h_{m-1})+N(h_{m-2})+\mathbf 1_{m=3}\big).
\]
In fact the particular inverse has denominator at least \(4(m-1)\) in degree \(m-2\); the two derivatives cost at most \((m-1)(m-2)\), and multiplication by \(x\) followed by the inverse raises the smaller exponent by at most two. The constant-term bound also gives \(|\langle x^\epsilon Q_m\rangle|/J_m\le C N(Q_m)\).

Consider a remaining term in (1) with \(k\ge1\) factors from \(S\), of reduced degrees \(d_i\ge1\), and \(l\) powers of \(s\) from the weight, so \(\sum d_i=d-l\). Exclude \((k,l)=(1,0)\), the linear term just treated. After division by \(nJ_m\) the terms for this \(k,l\) are bounded in sum by
\[
C^{k+l}\frac{\binom{n+k-1}{k}}{n}
\sum_{\sum d_i=d-l}
  \kappa^{d-l-\max d_i}\prod_i N(h_{d_i+2}). \tag{3}
\]
To see the exponent, designate a largest factor. The smaller exponent in the product can exceed the smaller exponent of that factor by at most the sum of all the other degrees plus \(l+\epsilon\). The other factors have degrees \(d_i+2\); their extra twos and the \(l+\epsilon\) cost fit in \(C^{k+l}\). The total degree in the average is \(d+2k+\epsilon\), so the ratio of the contour powers of \(\lambda\) costs only \(\lambda^{2(k-1)}\). The \(k=0\) term and the prescribed right side of (1) cost at most \(C^d\).

The needed convolution estimate is
\[
\sum_{\sum d_i=D}\kappa^{D-\max d_i}\prod_i d_i!
 \le k K^{k-1}(D-k+1)!.
\]
Indeed, for \(a+b=H,\ 1\le b\le a\),
\[
\sum_{b\le a}\frac{\kappa^b a!b!}{(H-1)!}
=\sum_{b\le H/2}\frac{b\kappa^b}{\binom{H-1}{b-1}}
\le\sum_{b\ge1} b\kappa^b/2^{b-1}=:K<\infty .
\]
The binomial lower bound follows by choosing one element from each of \(b-1\) disjoint pairs. Designate the largest \(d_i\) first, at cost at most \(k\). Successively merging each next \(b\) into the effective factorial index \(a\) replaces that index by \(a+b-1\); it stays at least as large as the designated first part. Thus \(b\le a\) at every merge, and iterating the displayed sum proves the estimate.

Now induct with \(N(h_{d+2})\le\delta L^d d!\). Since \(k\le d,\ n\le d+1\),
\[
\frac{\binom{n+k-1}{k}}{n}(d-l-k+1)!
\le \frac{(2e)^{k-1}}{k!}\,d!.
\]
Here the binomial divided by \(n\) is at most \((2d)^{k-1}/k!\), and the largest \(k-1\) factors of \(d!\) have geometric mean at least \((d!)^{1/d}\ge d/e\). Hence (3), summed and normalized by \(\delta L^d d!\), costs at most
\[
\sum_{(k,l)\ne(1,0),\ k\ge1,\ l\ge0}
 C_1^{k+l}\delta^{k-1}L^{-l}.
\]
Choose \(\delta>0\) small for the \(k\ge2,l=0\) terms, then \(L\) large for the \(l\ge1\) terms. The normalized particular-solution cost is \(O(L^{-1}+L^{-2})\) for \(d\ge3\), and the source costs at most \(C^d/(\delta L^d d!)\). Increasing \(L\) makes the total less than one and covers the two base degrees \(d=1,2\). This closes the induction. Converting \(w,\bar w\) back to \(x,y\) costs at most \(2^m\) in coefficient sum, proving the stated upper bound.

Thus the order-by-order absolute estimate reaches factorial scale but cannot certify a positive radius. Equation (2) leaves an older-order remainder of unrestricted sign; no lower bound on any superexponential subsequence of the **actual** jet follows. Convergence of the core and the Navier–Stokes proposition both remain unresolved.
