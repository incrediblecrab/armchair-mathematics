I don’t know a pre-paper counterexample to either part. The most useful shortcut I know is for **(ii)**: a single negative rational evaluation of a Wronskian can disprove interlacing without locating the outermost roots. For the three searches, I’d use these classical constructions and tests:

1. **Nearly balanced \(K_{a,b}\): count by positive and negative mass, then test the midpoint directly.** The elementary stars-and-bars generating function for one block is
   \[
   D_j(p,q)=[u^pv^q]\left(\frac{1-uv}{(1-u)(1-v)}\right)^j.
   \]
   Thus \(B_j(s,h)\) is the sum of \(D_j(p,q)\) over \(p-q=h,\ p+q\le s\). This gives an independent check on the proposed recurrence. For \(d=2n\), Lagrange interpolation at \((2j+1)^2\) gives the midpoint certificate without constructing \(Q\):
   \[
   H(-\tfrac12)=
   \frac{((2n+1)!!)^2}{4^n}
   \sum_{j=0}^{n}
   \frac{(-1)^j H(j)}{(2j+1)(n-j)!(n+j+1)!}.
   \]
   The prefactor is positive, so the exact rational sum alone decides the sign test.

2. **Complete graph minus a matching: use the classical orthogonal-polynomial families for the two endpoints of the calculation.** The cross-polytope and type-\(A_d\) root-polytope polynomials have binomial forms
   \[
   C_d(s)=\sum_{j=0}^d2^j\binom dj\binom sj,\qquad
   A_d(s)=\sum_{j=0}^d\binom dj\binom{d+j}{j}\binom sj.
   \]
   After rotation, these are, up to normalization, Meixner–Pollaczek polynomials with \((\lambda,\phi)=(1/2,\pi/2)\) and continuous Hahn polynomials with all four parameters \(1/2\), respectively. Koekoek and Swarttouw’s *The Askey-scheme of hypergeometric orthogonal polynomials and its \(q\)-analogue* is a pre-paper source for both families. Their individual real-rootedness does **not** settle the matching-deletion family. But writing the proposed rotated polynomial as \(U(y)+rV(y)\) gives an exact way to find candidate collisions for *all* \(r\) at fixed \(N\): away from \(V=0\), isolate the real zeros of \(U'V-UV'\) by Sturm and recover \(r=-U/V\). Common zeros of \(U,V\) need separate treatment. A collision is a search lead; a deficient real-root count at an allowed **integer** \(r\) is the certificate.

3. **Largest-part deletion in \((b,m,m)\): use Hall’s theorem for the count and the residue criterion for interlacing.** For the count, make one token per positive or negative unit and match opposite signs across parts. Tokens from two distinct positive parts collectively see every negative token, so a Hall deficiency can occur only within one part. Its size there is \(\max(0,p_j+q_j-h)\); each unmatched pair in that part costs one extra edge via another part. This justifies the proposed overload subtraction directly from the graph. For the test, let \(F,G\) be the rotated parent and child, with positive leading coefficients. If they weakly interlace, then after cancelling common factors \(G/F\) has simple poles with positive residues. Consequently
   \[
   F'(t)G(t)-F(t)G'(t)\ge 0\qquad(t\in\mathbb R),
   \]
   by differentiating the partial fractions. Thus **one rational \(t\) with an exact negative value disproves (ii)** for that legal deletion. Separate square-free Sturm counts, with multiplicities restored, would establish the stronger finding that both polynomials nevertheless satisfy (i).
