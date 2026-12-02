REPORT:

**The doubling hypothesis holds. It gives \(g(D(15,q))=g(D(16,q))=20\) for every prime power \(q\ge4\).** The construction attains the paper’s lower bound, so it rules out a counterexample at these two levels. The general conjecture remains undecided.

For the doubling proof, put \(T_x(w)=\begin{pmatrix}x&-w\\1&0\end{pmatrix}\) and \(S(a)=\begin{pmatrix}1&0\\-1/a&z/a\end{pmatrix}\). Exact multiplication gives
\[
S(b)T_z(b)T_z(-b)=T_{z^2}(-ab)S(a).
\]
Cyclically shift the doubled word by one place so its pairs are \((-a_{i+1},a_{i+1})\). Applying the identity with \(a=a_i,\ b=a_{i+1}\) makes the \(S\) factors telescope. Since \(\det S(a)=z/a\ne0\), the doubled and reduced monodromies are conjugate over \(\mathbb F_q(z)\), hence their polynomial traces agree. The transfer trace is the cyclic matching polynomial: a size-\(j\) matching contributes its weight times \((-1)^j x^{n-2j}\). Because \(-a_i a_{i+1}=-(\prod_r f_r)f_i\), every size-\(j\) matching sum is scaled by the same factor \((-\prod_r f_r)^j\). Thus \(P_f(z)=z^m\) implies \(P_e(z)=z^{2m}\).

**Explicit circuit.** For the proposed five weights, the exact matching sums by size were \((1,0,0)\); for the ten doubled weights they were \((1,0,0,0,0,0)\). Choose any \(t\in\mathbb F_q\setminus\{0,-1,-2\}\), put \(B=(t+1)/(t^2(t+2))\), and take
\[
h=(1,B,-t-2,-B,t,B,t+2,-B,-t-1,B).
\]
Start at the zero edge. Add the increments \((h,-h)\) **without reversing** the second half, alternating left and right starting on the left. At each step hold the opposite vertex fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after computing \(l_2\).

Symbolic replay returned **both endpoints to zero** at \(k=16\). All 300 cyclic incidence residuals vanished there, and all 280 vanished after projection to \(k=15\). The 20 cyclic two-step color differences were exactly the listed increments, so none vanished, including across the closing edge. These identities specialize in every characteristic: the only inverted factors are \(t,t+1,t+2\), and every field of order at least four has an admissible \(t\). Concretely, over \(\mathbb F_7\) at \(t=1\), \(h=(1,3,4,4,1,3,3,4,5,3)\) gave 20 distinct vertices at both levels.
