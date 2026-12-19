REPORT:

**The vertical-chord split cannot produce a counterexample on a positive-slope-product triangle face.** The dictionary attains the exact minimum and maximum \(A\) on that face, and therefore every split moment pair between them. In fact, vertices and axis crossings suffice. This rules out the proposed mechanism, not counterexamples to Conjecture \(\Sigma\) elsewhere.

The control split gave \((A,B)=(1/2,3/2)\), with exact dictionary face interval \(0\le A\le4/5\). Its matching mixture is
\[
\tfrac58(4/5,4/3)+\tfrac38(0,16/9)=(1/2,3/2).
\]
On a regenerated grid, all **208** eligible faces had split \(A\) strictly inside the interval certified by the full dictionary LP, including all leaf roots and cross-cables. A second sweep checked both endpoint constructions on **534** positive cycles. Endpoint equality does occur: at \(\rho=2\), take triangle vertices
\[
(-1,-1),\quad(3/4,-5/12),\quad(-1/8,5/2)
\]
and interior site \((-1/8,1/6)\). The masses are \((5,12,2,30)/49\), and the cables on \(02,03,12,13\) are \((10,30,12,60)/343\). Splitting gives \((1/4,5/3)\), exactly at the lower end of the dictionary interval \([1/4,9/16]\).

**Exact interval for every eligible split.** By coordinate reflections and scalings, write the two chord-end sides as
\[
x_j(z)=(z-1,jz-1),\qquad
j=a,\ 0\le z\le L;\qquad j=b,\ 0\le z\le w,
\]
with \(0<a<1<b\). This normalization works because the two sides extend in the same horizontal direction from their shared vertex, and the ray from that vertex to the origin lies strictly between them. The shared vertex \(h=(-1,-1)\) has positive mass in the split. Its two force balances make \(\rho\) a weighted average of incident cable slopes, so \(\rho\le b\).

On the exposed face,
\[
B=(1-a)(b-1)-abA.
\]
Put \(k=(b-1)/(b-a)\) and \(t=(1-a)/(b-a)\). The identities \(Eu=Ev=Euv=0\) give total \(z\)-weighted masses \(k,t\) on the two sides, with respective \(z\)-weighted means
\[
M=1+\frac{bA}{b-1},\qquad N=1-\frac{aA}{1-a}.
\]
Thus \(M\le L,\ N\le w,\ A,B\ge0\) bound **every** face design by
\[
\boxed{\displaystyle
A_-=\max\!\left(0,\frac{(1-a)(1-w)}a\right)
\ \le A\le\
A_+=\min\!\left(\frac{(b-1)(L-1)}b,\frac{(1-a)(b-1)}{ab}\right).}
\]

**Endpoint certificates.** It suffices to construct the cables at rate \(b\): mixing them with the reset cables \(p_ip_j\), with weight \((\rho-1)/(b-1)\) on the rate-\(b\) cables, gives (2.1) at the actual rate without changing either moment. In the constructions below, distributing \(z\)-weighted mass \(d\) on \([s,T]\) with mean \(m\) means placing ordinary masses \(d(T-m)/(s(T-s))\) and \(d(m-s)/(T(T-s))\) at the endpoints.

- **Minimum.** If \(w\ge1\), the vertical-axis pair attains \(A_-=0\). Otherwise evaluate \(M\) at \(A_-\), put mass \(t/w\) at \(H=x_b(w)\), distribute \(z\)-weighted mass \(k\) on the low side at \(1,T=\min(L,1/a)\) with mean \(M\), and put the remainder at \(h\). The remainder is \(t(1-w)(bw-aT)/(aTw)\ge0\). Counting \(h\) as the low site \(z=0\), use
  \[
  J_{zH}=\frac{p_z(1-akz)}w,\qquad J_{zy}=\frac a w\,p_zp_yzy
  \]
  for low sites \(z,y\). These are nonnegative. The low-low cables supply force \(p_zakz(z-M)(1,a)/w\); adding the hub cable gives exactly \(p_z(z-1,b(az-1))\). Centering then balances the hub.
- **Maximum.** If \(L\ge1/a\), the horizontal-axis pair attains \(A_+\). Otherwise evaluate \(N\) at \(A_+\), put mass \(k/L\) at \(x_a(L)\), distribute \(z\)-weighted mass \(t\) on the high side at \(1/b,W=\min(1,w)\) with mean \(N\), and put the remainder at \(h\). That remainder is at least its value at \(W=1\), namely \(k(L-1)(1/L-a)\ge0\). Here \(B=(b-1)(1-aL)>0\). Use
  \[
  J_{ij}=p_ip_j\left(1-\frac{(b-1)v_iv_j}{B}\right).
  \]
  Centering and \(Euv=0\) give (2.1). The only pair that can have positive height product is \(h,x_a(L)\), whose product is exactly \(B/(b-1)\), so no cable is negative.

Every site used is a vertex or an axis crossing. Mixing the two endpoint designs matches the split’s \(A\), and the face equation then matches its \(B\) exactly. Positive diagonal scaling preserves that match.
