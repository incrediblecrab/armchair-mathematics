REPORT:

**The rooted broom inequality holds for every finite connected cap \(A\) and every integer \(\ell\ge0\).** The exact computation gives a uniform proof, not just a search cutoff. Consequently, replacing the shorter of two sides meeting only at \(x\) by a path of the same height preserves radius and cannot increase \(R\). This supports the paper’s statement but does not prove it for graphs with no such reduction. No counterexample to \(R\ge\mathrm{rad}\) was found.

**Bridge check.** Detach the cap with one outside leaf. If its distance to a farthest cap vertex is \(L\ge2\), Yang–Lu gives \(R\ge L/2+\sqrt2-1\), exactly the index of the length-\(L\) path. Restoring the outside endpoint’s true degree \(d\) increases the original-minus-path difference by
\[
(1-d^{-1/2})(2^{-1/2}-c^{-1/2})\ge0,
\]
where \(c\ge2\) is the degree of the first cap vertex. For \(L=1\) nothing changes. This also settles root degree \(k=1\). The cases \(\ell=0,1\) follow directly from Yang–Lu for height \(h\ge2\); for \(h=1\), the star comparator has \(R=\sqrt{\ell+1}\le\sqrt{|A|+\ell-1}\le R(G)\). Height zero is unchanged.

**Uniform certificate for \(k,h,\ell\ge2\).** Suppose a violating cap has minimum order for its \(\ell\). Protect a geodesic \(x=p_0,\ldots,p_h=y\). Every cap vertex off this path has degree at least five: otherwise the paper’s weak deletion lowers or preserves \(R\). Keeping the component of \(x\) preserves the geodesic, so the new height is at least \(h\) and its broom comparator costs at least as much. This would give a smaller violation.

Write \(d_u=\deg_A(u)\), \(s=\sum_{u\sim x}d_u^{-1/2}\), \(t=1/\sqrt2\), \(s_0=(k-1)/2+t\), and \(p=\sqrt{k+\ell}\). Only \(p_1\) among the neighbors of \(x\) lies on the geodesic, hence \(s<s_0\). Let \(W\) be the cap weight avoiding \(x\), and \(W_0=(h-2)/2+t\) its path counterpart. The exact original-minus-broom difference is \(W-W_0+J\), where
\[
J=\frac{\ell+s}{p}-\frac{\ell+t}{\sqrt{1+\ell}}
   \ge \frac{s-s_0}{p}.
\]
Indeed, with \(z=\sqrt{1+\ell}/p\le1\), one has \(pJ=s-k+(k-1)/(1+z)+(1-t)/z\).

Two reflections give the contradiction:

1. **A violation forces a large degree within distance two of \(x\).** Delete \(x\), double the remainder, and identify corresponding neighbors of \(x\), coalescing duplicate edges. The two copies of \(y\) are at distance \(2(h-1)\), so Yang–Lu on their component gives total reflected weight at least \(2W_0\). Put \(M=\max_{\mathrm{dist}(x,v)\le2}\sqrt{d_v}\). At a boundary vertex of degree \(d=1+a+b\), with \(a\) forward and \(b\) lateral edges, the reflected degree is \(2a+b\). Its contribution to the saving from \(2W\) is at least
\[
\frac{2a(1-\sqrt\rho)+b(1-\rho/2)}{M\sqrt d}
\ge\frac{d-2}{2M\sqrt d},\qquad \rho=\frac d{2a+b}.
\]
Here lateral edges are split using \(\sqrt{\rho_u\rho_v}\le(\rho_u+\rho_v)/2\); forward terms are nonnegative whenever present. Summing and using \(\sum_{u\sim x}\sqrt{d_u}\ge k^2/s\) gives \(W-W_0\ge(k^2/s-2s)/(4M)\).

   Thus the broom is certified if \(1-2u^2\ge Lu(e-2u)\), where \(u=s/k\), \(L=2M/p\), and \(e=2s_0/k\). Since \(e-2u>0\), we may round \(L,e\) upwards. For \(k=2,\ M^2\le17\), use \((L,e)=(33/8,121/100)\); for \(k\ge3,\ M^2\le9(k+2)/2\), use \((17/4,8/7)\). The exact discriminant margins \(8(L-1)-L^2e^2\) are respectively \(55951/640000\) and \(118/49\), both positive. By integrality in the first case, a violation therefore forces **degree at least \(9(k+2)/2\) within distance two**, for every \(k\ge2\).

2. **That degree must grow without bound.** Double \(A\), now sharing its full closed radius-\(r\) ball about \(x\). Shared degrees never decrease, so if \(I_r\) is the original weight inside the ball, the reflected weight is at most \(2R(A)-I_r\). The mirrors of \(y\) are at distance at least \(2(h-r)\). Substituting Yang–Lu and the bound on \(J\), a violation requires
\[
I_r<r-1+T_k,\qquad T_k=2s_0/\sqrt{k}.
\]
For a degree-\(D\) vertex within distance \(j\) of \(x\), take \(r=\min(j+2,h)\) and let \(M'\) be the largest square root of a degree within two steps of that vertex. Charge each neighbor of degree \(d\) the amount \(1/[\sqrt d(M'+\sqrt d)]\) on each incident edge. No edge is overcharged: for endpoint square roots \(a,b\le M'\), \(b/(M'+a)+a/(M'+b)\le1\). At most three neighbors lie on the protected geodesic and only \(y\) can be a leaf. Thus the mean neighbor inverse square root is at most \(9/20+11/(10D)\). Jensen’s inequality gives
\[
I_r\ge\frac{D}{1+M'(9/20+11/(10D))}.
\]

   Put \(v=\sqrt{(k+2)/4}\). For \(j\ge2\), \(j+1+T_k\le v(j+1+7/4)\), using \(\sqrt{k}\le\sqrt2(2v-1)\). Hence degree at least \(v^2d\) within distance \(j\) forces degree greater than \(v^2m^2\) within distance \(j+2\), where
\[
m=\frac{d/(j+1+7/4)-1}{9/20+11/(10d)}.
\]
Starting with the first reflection, exact rational substitution gives the successive \((j,d)\) certificates
\[
(2,18)\ \longrightarrow\ (4,29)\ \longrightarrow\ (6,45)\
\longrightarrow\ (8,76)\ \longrightarrow\ (10,169).
\]
Now \(169=(10+3)^2\). For every even \(j\ge10\), substituting \(d=(j+3)^2\) gives \(m>2(j+2)\ge j+5\). Induction forces unbounded degree in the same finite cap, a contradiction.

**Consequence for actual glued graphs.** For a retained side \(B\), replacing the \(\ell\)-leaf boundary sum by \(b=\sum_{u\in N_B(x)}d_u^{-1/2}\le\ell\) only improves the comparison: its coefficient is \(1/\sqrt{k+\ell}-1/\sqrt{1+\ell}\le0\). If \(B\) has height at least \(h\), eccentricities in \(B\) are unchanged, and no vertex on the replaced side beats \(x\). Thus the radius is unchanged.

For an explicit check, take cycles \(0,1,2,3,0\) and \(0,4,5,6,0\), then replace the second by \(0,4,5\). Both radii are \(2\): vertex \(0\) has eccentricity two and vertices \(2,5\) are four apart. The original has four \((2,4)\) and four \((2,2)\) edges, giving \(R=2+\sqrt2\). The replacement has three \((2,3)\), two \((2,2)\), and one \((1,2)\) edge, giving \(R=1+(\sqrt6+\sqrt2)/2\). The decrease is strict, and neither graph violates the paper’s inequality.
