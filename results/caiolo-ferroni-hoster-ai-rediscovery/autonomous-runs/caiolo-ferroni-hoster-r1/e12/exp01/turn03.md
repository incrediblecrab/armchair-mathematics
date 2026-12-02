REPORT:

**Neither two-control Vámos schedule gives a counterexample.** For \(n=(4,4,4,4,n_5,n_6)\), **every** pair of integers \(n_5,n_6\ge5\), and each shared allowance \(k=0,1,2\), the dual Chow polynomial has exactly \(12+k\) **distinct, strictly negative** zeros. The two schedules give the same polynomial coefficient by coefficient, even for unequal control sizes. It is also invariant under exchanging \(n_5,n_6\). This rules out the proposed family, not a counterexample elsewhere.

**Exact polynomials and Sturm results.** Each row gives the coefficients of \(H^*\) in ascending order through the middle; the rest are determined by \(h_j=h_{12+k-j}\). Each row applies to both schedules and both control orders. In every row the exact Sturm triple \((\deg Q,V_Q(-\infty),V_Q(0))\) is **\((12+k,12+k,0)\)**, with no factor of \(x\) removed.

| \((n_5,n_6)\) | \(k\) | Coefficients through the middle |
|---|---:|---|
| (5,5) | 0 | 5072841, 26993408283, 3672654439029, 93397171964615, 767138406841814, 2543741846389312, 3757277005582956 |
| (5,5) | 1 | 5176487, 56958834653, 12010198629521, 434654176282111, 4953137219968596, 22817399943377665, 47792380874202537 |
| (5,5) | 2 | 4452437, 100781681537, 32698787907781, 1663205629481231, 25846140415183149, 161658760556294678, 465438322947517583, 657885034080084435 |
| (6,11) | 0 | 153627259, 741072793610, 97009132736929, 2415762408867700, 19598672814757651, 64554774587153515, 95149734102199720 |
| (6,11) | 1 | 289019041, 2891060124594, 584416247474038, 20649536440290129, 231845949463488124, 1058613830878902331, 2208085785021313606 |
| (6,11) | 2 | 435232475, 8980169955926, 2788162145378357, 138198883432787370, 2112200848416308514, 13071957825058689392, 37412977116093185898, 52780782952881362557 |
| (9,17) | 0 | 3039209929, 13800164360749, 1766863249842803, 43481136875849799, 350323827874661442, 1149628679351565000, 1692485575908120268 |
| (9,17) | 1 | 9690755647, 90710239849669, 17868135842553359, 622494774624399131, 6929505010682316010, 31480661349428225621, 65507779102898634337 |
| (9,17) | 2 | 24341958441, 467290025068099, 140853022578047931, 6868004072679831125, 103900681694534905479, 638915694942740250236, 1822133393697742011793, 2567655068800019196017 |

**Certificate for unbounded control sizes.** For each schedule, all 192 monotonicity cover inequalities and all 4,096 ordered submodularity inequalities on the 64 masks passed. I used the specified occupancy rank and flat test, then computed the bottom-to-top entry of \(A^{-1}Z(-x)\) with the binomial containment multiplicities. At \((5,5),k=0\), for example, there are 7,797 flat types representing 27,520,199 labelled flats.

Put \(s=12+k\), \(m=\lfloor s/2\rfloor\), and write \(H^*=(1+x)^sG(x/(1+x)^2)\). For each control let \(d_i=\min(n_i,5+k)\) and \(t_i=n_i-d_i\). Within each fixed \((d_5,d_6)\) region, the computation gives
\[
G(y)=\sum_{a,b}\binom{t_5}{a}\binom{t_6}{b}C_{ab}(y).
\]
This is a finite identity, not an extrapolation: before a control block becomes full in a flat chain, its last partial occupancy is less than \(d_i\). Choosing those elements contributes \(\binom{n_i}{j}\); choices nested inside them no longer depend on \(n_i\). Shifting this binomial basis gives the displayed expansion. Equivalently, its coefficients can be rebuilt by forward differences at \(t_i=0\), through order \(d_i-1\) on each variable-size axis.

The following are exact common sign certificates. Set \(D=2^{32}\). For every nonzero \(C_{ab}\), its constant and degree-\(m\) coefficients were positive, and at the listed numerators, in order starting at \(j=1\),
\[
(-1)^{j-1}D^m C_{ab}(-L_j/D)>0.
\]

| \(k\) | Nonzero \(C_{ab}\) checked, counting both schedules | \(L_1,\ldots,L_m\) |
|---:|---:|---|
| 0 | 50 | 537435, 29333594, 202746443, 804562028, 3216858142, 33922733953 |
| 1 | 96 | 267004, 18770078, 139506494, 543447537, 1869854624, 9281806856 |
| 2 | 156 | 132875, 12098538, 97625324, 381780965, 1210575489, 4386905077, 44504225052 |

Every region has \(C_{00}\ne0\), so the nonnegative binomial weights preserve **strict** signs for every control size. Thus \(G(-z)\) has a root in each consecutive separator gap and one beyond the last separator, exhausting its degree \(m\). Each negative root \(y\) of \(G\) gives two distinct negative reciprocal roots of \(H^*\), since \(x+x^{-1}=1/y-2<-2\); odd \(s\) contributes the remaining simple root at \(-1\).
