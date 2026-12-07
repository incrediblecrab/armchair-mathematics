REPORT:

**The two-rail face hypothesis is ruled out.** For these quadrilaterals, the entire interval of \(A\) attained by finite designs on \(3A+B=1\) is attained on the dictionary. An extremal rail cut can lie outside the dictionary, but that does not mean it can carry mass. There is no escaping pair to use in the proposed scaling argument. This does not settle Conjecture \(\Sigma\) away from this face.

**Exact computation.** Write \(E=(a,b,c,d)\) for the two parameter intervals \([a,b]\) and \([c,d]\). For the family
\[
E=\left(\tfrac12,\tfrac75,\tfrac23,\frac{6(4r+1)}{5(4r+3)}\right),\qquad \rho=r\ge4,
\]
the unrestricted and dictionary face intervals were both computed symbolically as
\[
0\le A\le \frac{16r^2-28r+27}{15(16r^2-12r+3)}.
\]
For example, at \(r=4\) the right endpoint is \((A,B)=(57/1055,884/1055)\). Take the sites, in order,
\[
x_1(5/9),\quad x_1(6/5),\quad x_2(2/3),\quad x_2(102/95).
\]
The last two are vertices; the first two are leaf roots from those respective vertices. Divide the following masses and conductances by \(25\,552\,944\):
\[
p=(1353024,10020660,6013440,8165820),\qquad
(J_{13},J_{24},J_{34})=(5412096,15866045,6402240).
\]
All other cables vanish. Exact substitution gives (2.1). The matching upper certificate restricts every occupied first-rail parameter to \([5/9,6/5]\); the reciprocal-secant inequality below then reduces to \((57-1055A)/340\ge0\). This bounds **all** rail sites, including roots from all four vertices. In the broader search, both endpoints were certified by exact rational designs in 1,412 instances; numerical envelope and dictionary endpoints also matched in all 1,456 feasible instances of a separate sweep.

**Why the interval cannot escape.** Decompose \(\Lambda x_i(z)=f_i(z)d_i-g_i(z)d_j\), \(j\ne i\), and put \(D_i(z,y)=2(yf_i(z)-zg_i(z))\). The exact formulas are
\[
\begin{aligned}
2(f_1,g_1)&=((3-r)z+2r-3,\ (1-r)z+2r-1),\\
2(f_2,g_2)&=((3r-1)z+1-2r,\ 3(r-1)z+3-2r).
\end{aligned}
\]
Clip each rail to \(g_i\ge0\), as required by normal balance. At the two lowest occupied parameters \(s,t\), tangential balance gives \(D_1(s,t),D_2(t,s)\le0\); at the two highest it gives the reverse inequalities. Indeed, at a rail site \(z\), for any opposite reference parameter \(y\),
\[
\frac{p_zD_i(z,y)}{2y}
=\sum_{\rm same}J_{zw}(z-w)+z\sum_{\rm opposite}J_{zw}(1-w/y).
\]
At a lower corner both sums are nonpositive, and at an upper corner both are nonnegative.

Take the coordinatewise least pair satisfying the lower inequalities and the greatest pair satisfying the upper ones. These exist whenever the face is feasible: \(D_i(z,y)/(2y)=f_i(z)-zg_i(z)/y\) is nondecreasing in \(y\), so the compact lower-pair set is closed under coordinatewise minimum, and the upper-pair set under maximum. Denote the resulting enclosing intervals by \([l,h]\), \([L,H]\).

On the face, \(2s\,p_1(s)\) and \(2t\,p_2(t)\) are probability laws. From \(Eu=Ev=Euv=0\), their means are \(m=1+3A\) and \(n=1-A\), and their reciprocal means sum to \(2\). Write \(C(a,b;m)=(a+b-m)/(ab)\), the reciprocal mean of the endpoint law with mean \(m\). The outer interval is therefore given by
\[
0\le A\le\tfrac13,\qquad l\le m\le h,\qquad L\le n\le H,\qquad
C(l,h;m)+C(L,H;n)\ge2.
\]
These conditions suffice for the moments: the two outer endpoint laws give reciprocal sum at least \(2\). Intersecting their intervals with \([1,2]\) and \([2/3,1]\) gives endpoint laws with sum at most \(2\), since \(C(1,2;m)+C(2/3,1;n)=2\). Mixing gives exactly \(2\).

It suffices to route cables at the two endpoints of this outer interval. The axis endpoints have two-site designs. Every other endpoint either saturates the reciprocal inequality or makes one rail a singleton.

- **Reciprocal equality.** Use the outer endpoint laws. Couple the marginals \(p_i(z)z g_i(z)\) in increasing order and set \(J_{st}=\pi_{st}/(st)\). The marginal totals agree by the moment identities, and the remaining tangential loads sum to zero on each rail by centring. An increasing \(2\times2\) coupling has a zero off-diagonal entry: on each rail there is an end coupled only to its matching opposite end. Its residual has the correct sign by the corner inequality, so one nonnegative same-rail cable balances that rail.
- **Singleton.** If the hub parameter is \(y\), the opposite residual is \(p_zD_i(z,y)/(2y)\). On rail 1 the quadratic \(D_1\) opens upward, is negative at \(1\), and positive at \(2\); trim the lower end to its smaller root if necessary. On rail 2, \(D_2\) opens downward, is negative at \(2/3\), and positive at \(1\); trim the upper end to its larger root if necessary. Neither trim removes the prescribed mean. Nor does it destroy reciprocal feasibility: writing \(D_i(z,y)=e z^2+f z+g\), direct expansion gives \(e\,E[z]+f+g(2-1/y)=0\). Thus for the new endpoint law, \(g(C-(2-1/y))=E[D_i(z,y)/z]\). At the trimmed end the integrand is zero. For a lower trim, the unchanged upper end has \(D_i\ge0\) and \(g>0\); for an upper trim, the unchanged lower end has \(D_i\le0\) and \(g<0\). The unchanged-end signs follow from the corner inequalities: a lower trim is possible only at an upper singleton hub, and conversely. After trimming, the residual changes sign only from negative to positive. Its zero total therefore gives nonnegative upper-tail sums, exactly the consecutive-cable tensions after division by site spacing.

Finally, **every massive site used by this construction is in \(S\)**. An envelope end is an original vertex, a normal tangency, or satisfies its own \(D_i=0\): otherwise that coordinate could move farther outward while preserving both corner inequalities. At a massive end with \(D_i=0\), the two same-sign sums displayed above must vanish term by term. The site is therefore a leaf attached only to the matching opposite corner. That neighbour cannot be a tangency, since \(g=0\) forbids cross-cables. If it is a vertex, the leaf is in \(S\) by (A.2); if it is itself a cut, both sites are leaves and form an axis pair. The only remaining constructed sites are axis crossings or singleton trim roots. A massive trim root strictly inside the envelope must attach to a vertex hub: a nonvertex cut hub could attach only to its matching envelope corner, not to that interior root.

Mixing the two endpoint designs fills the interval. This explains the negative search result even in cases where the envelope calculation itself produces a non-dictionary root.
