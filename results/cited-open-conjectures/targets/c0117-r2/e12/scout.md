I don’t know of a pre-paper counterexample, and I haven’t evaluated a full coefficient \(D\) for the proposed parameters. The rectangle obstruction is exact, but it does not determine the sign of \(D\). There is also an in-range example showing why the proposed fringe bound needs a separate justification.

1. **Rectangle test: RSK, hook lengths, and Gessel’s determinant.** By RSK and the Frame–Robinson–Thrall hook-length formula, a rectangle of width \(k\) and height \(h\) contributes \(F(k,h)^2\), where \(F(k,h)=(kh)!\prod_{\ell=0}^{h-1}\ell!/(k+\ell)!\). The two proposed unordered splits are **all** the rectangle pairs: their heights satisfy \(1/h+1/g=5/12\), so the smaller height is either \(3\) or \(4\), forcing the other to be \(12\) or \(6\). Thus the exact rectangle-pair loss is
   \[
   E=2F(t,12)^2F(4t,3)^2+2F(2t,6)^2F(3t,4)^2.
   \]
   For odd \(t\), the positive product has no rectangle pair at degree \(5t\). To check whether the loss survives the other shapes, Gessel’s *Symmetric functions and P-recursiveness* (1990) gives the bounded-width count
   \[
   U_N(k)=(N!)^2[z^{2N}]\det\!\big(I_{i-j}(2z)\big)_{i,j=1}^{k}.
   \]
   Difference **adjacent widths** to obtain \(P_{N,k}=U_N(k)-U_N(k-1)\) before forming the products. This tests the requested coefficient, not a cumulative one.

2. **Growing deficits: Jacobi–Trudi and Stanley’s Young-lattice differential relation.** These classical tools give a finite sum requiring no partition enumeration. For \(N\ge2a\) and \(N>0\),
   \[
   b_a(N)=P_{N,N-a}
   =\sum_{q=0}^{a}(-1)^{a-q}
     \binom{2N-2q-1}{a-q}\binom Nq^2q!.
   \]
   A derivation starts by expanding the long first row:
   \(f^{(N-a,\mu)}=\sum_i(-1)^i\binom N{a-i}f^{\mu/(1^i)}\).
   Square and sum over \(\mu\vdash a\); the skew-tableau counts are path counts in Young’s lattice, where \(DU-UD=I\). Normal ordering and Vandermonde’s identity give the displayed sum. This computes all deficits through \(r\) in \(O(r^2)\) integer summands per size. The stable-range condition holds for every proposed split, so no fixed-\(r\) asymptotic assumption is needed.

3. **Fringe test: distinguish a count bound from a growth-ratio bound.** If \(h_u(j)=P_{u+1,j}/P_{u,j}\), then \(2u+1\) is **not** an upper bound throughout the proposed fringe. Take \(u=256,d=190,(i,j)=(1,189)\). The exact ratio is \(b_{68}(257)/b_{67}(256)\), and it satisfies
   \[
   h_{256}(189)\ \ge\ \frac{257^2}{68}\left(\frac{122}{123}\right)^2\ >\ 513.
   \]
   To see the lower bound, write \(f^{(189,\mu)}=\binom{189+a}{a}f^\mu G(\mu)\) for \(|\mu|=a\). On adding the 68th tail box, only one first-row hook changes, from \(H\) to \(H+1\), with \(H\ge122\). Thus \(G\) decreases by a factor no smaller than \(122/123\); averaging its square under the classical Plancherel growth rule gives the inequality. This rules out a **ratio-based justification** of the proposed loss bound, not the conjecture or necessarily the aggregate bound itself.

   A safe alternative is to discard the two positive fringe products. Writing \(p(s,k)=P_{s,k}\), the loss for a reflected pair is then at most \(p(u+1,i)A_v(j)+A_{u+1}(j)p(v,i)\). This can be tightened by marked-subsequence counting: for **every** \(\ell\le j\),
   \[
   p(s,j)\le \frac{\binom{s}{\ell}^{2}(s-\ell)!}{\binom{j}{\ell}},
   \]
   because one length-\(j\) increasing subsequence already contains \(\binom j\ell\) distinct marks. Taking the minimum over \(\ell\) and the existing tail bound gives a rigorous core-versus-fringe test without any assumption on \(h\).
