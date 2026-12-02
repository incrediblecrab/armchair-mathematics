REPORT:

**No counterexample.** Mixing the line and parabola constraints cannot break real-rootedness in rank five for **any prime power \(q\ge4\) and any \(m\ge3\)**. In the dual orientation, all **83,900** requested \((q,m,i,j)\) profiles passed, through dual rank 142. This rules out the primal hypothesis and gives evidence for Conjecture 7.3, not a proof of it.

**Rank five.** Write \(\Gamma(z)=a+bz+cz^2\), \(D=b^2-4ac\), \(I=q(q+1)\), and \(J=q^2(q-1)\). Adding either a line or a parabola strictly decreases \(D\), so the minimum always occurs at \((i,j)=(I,J)\). Even there,
\[
D\ \ge\ 760936932,
\]
with equality at \((q,m,i,j)=(4,3,20,48)\), where \(\Gamma=(2592,30102,14004)\) in ascending coefficient order. Also \(a,c>0\) and \(b>a+c\) throughout: \(\Gamma(0)>0\), \(\Gamma(-1)<0\), and \(\Gamma(-\infty)>0\) in the sense of its limiting sign. Thus both roots are negative.

The unbounded certificate uses exact finite differences. At the corners of their respective count rectangles, I expanded \(D(i,j)-D(i+1,j)\), \(D(i,j)-D(i,j+1)\), and \(D(I,J)\) in the basis \(\binom{q-4}{s}\binom{m-3}{t}\). Their bidegrees are at most \((22,8)\): single-cap coefficients have total degree at most four in the cap and complement sizes, before substitution and multiplication by the cap counts. **All nonzero Newton coefficients were positive**; the minimum constant terms were \(14808696,\ 1103004,\ 760936932\), respectively. The two first differences are affine in \((i,j)\), so corner positivity suffices. The same test for \(a,c,b-a-c\) gave minimum constant terms \(2592,14004,13506\), with no negative Newton coefficients.

**Duals.** For every requested \((q,m)\), the four corner polynomials of degree \(d=\lfloor(q^2+m-6)/2\rfloor\) had common alternating signs at \(d-1\) negative rational cuts. Together with the signs at zero and negative infinity, these certify \(d\) distinct negative roots for **every** profile in the rectangle by affinity. For example, at \((q,m)=(4,3)\), the cut magnitudes in increasing order were
\[
11/131072,\quad 3/512,\quad 5/128,\quad 5/32,\quad 1/2.
\]
No rectangle required individual Sturm tests. Each negative \(\Gamma\)-root gives two negative reciprocal \(H^*\)-roots; the only possible remaining root is \(-1\).

**Computation and additivity.** I used \(QH^*=C\) with \(Q_g=(-1)^g(1+\cdots+x^g)\) and \(C_g=(-x)^g\). For a single size-\(s\), rank-\(k\) cap, a proper flat either contains fewer than \(k\) cap points and has Boolean lower interval, or contains the entire cap and \(h\) outside points and has lower interval \(L(U_{k,s})\times B_h\). In the dual, the cap is on the complement, with bound \(n-5-s+k\).

The corrections add because a cap can change a permutation’s prefix rank from uniform only if its first five elements violate that cap, and those five cannot violate two caps. Thus rank-sequence counts add by single-cap corrections, also after reversing and complementing the sequence for duality. Flag counts are linear in these counts: along nested prefixes, inclusion–exclusion over same-rank extensions inside the next prefix enforces flatness. Theorem 4.9 then gives the same affinity for \(\Gamma\). For example, the entire \((q,m)=(4,3)\) primal rectangle is
\[
\Gamma_{i,j}=(2940,36918,18172)-i(15,288,170)-j(1,22,16).
\]
