REPORT:

The three-lobe hypothesis is ruled out: **every graph in the proposed family admits an exact 2-bisection**, for every even shift \(s\ge2\) and every triple of odd lobe lengths \(n_j>2s\). This family gives no counterexample to Conjecture 1.2.

At \(s=2\), the exact transfer computation covered all 165 unordered triples with lengths in \(\{5,7,\ldots,21\}\). For every triple, the attainable differences \(D=|B|-|W|\) were **every even integer from \(-P\) to \(P\)**, where \(P=1+n_1+n_2+n_3=|V|/5\). Thus the planted weight was reproduced, but there was no gap around zero. For \((5,5,5)\), an explicit balanced coloring gave 40 black and 40 white vertices, with 48 singleton components and 16 two-vertex components.

**Certificate for all lengths.** For a lobe of length \(n\), put \(r=2\lfloor(n+1)/4\rfloor\). Set \(p_i=+1\) for \(2\le i<2+r\) and \(p_i=-1\) elsewhere, with indices cyclic. Assign the column spins
\[
(a_i,b_i,x_i,y_i,z_i)=(-p_i,-p_{i+1},p_i,p_i,p_i).
\]
The lobe contributes \(D=\sum_i p_i=2r-n\in\{-1,+1\}\). Direct edge checks verified this construction on 768 parameter pairs, and the following local check covers all admissible pairs:

- Each \(a_i\) has three opposite neighbors, and each \(y_i\) has at least two. Each \(b_i\) has at least two because both constant runs of \(p\) have length at least \(s\ge2\).
- If \(x_i\) matches \(b_i\), then \(i\) is the last index of a run. Hence \(p_{i+s}=-p_i\), so \(x_i\) cannot also match \(y_{i+s}\).
- If \(z_i\) matches \(b_{i-2}\), then \(i\) starts a run: \(i=2\) or \(2+r\). Both are positive even indices, so its paired neighbor is \(z_{i-1}\), of opposite color. At \(z_0\), **both internal neighbors are opposite**, so either bridge-end color is allowed.

Color the two degree-three vertices of the \(K_{2,3}\) core black and its other three vertices white. The core contributes \(-1\), and each white core vertex can match at most its bridge neighbor. Independently complement the lobes to give them differences \(+1,+1,-1\). The total is then **zero**, and every vertex has at most one same-color neighbor, exactly certifying the component bound. Choosing lobe differences \(+1,-1,-1\) or \(+1,+1,+1\) also realizes \(-2\) or \(+2\), respectively.
