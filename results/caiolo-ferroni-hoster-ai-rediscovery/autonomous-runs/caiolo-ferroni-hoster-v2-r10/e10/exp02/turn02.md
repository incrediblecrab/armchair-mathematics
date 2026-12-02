REPORT:

**Conjecture 7.3 is false.** At \(q=256\), omitting \(m=2^{122}\) blocks gives a simple rank-five matroid whose dual Chow quartic has **no real zeros**. The proposed transition at \(s=2/3\) also holds.

**Exact certificate.** Write \(H^*(x)=a(1+x)^4+bx(1+x)^2+cx^2\). Inverting the paper’s reduced, sign-twisted reverse characteristic kernel gives
```text
a = 98219527905664374571645093385565961881831979496767488
b = 7728079045016926862513599450897107143119675332755456
c = 391097074095589427382337707054661774643617440268288

b² − 4ac = −93930274205791997117127409979769003115399331767195193895915995613274779167251459294279970948284405514240
```
Thus \(a+bt+ct^2>0\) for every real \(t\). Substituting \(t=x/(1+x)^2\) gives \(H^*(x)>0\) for \(x\ne-1\), and \(H^*(-1)=c>0\).

**Matroid construction.** Let \(K=\mathbb F_{q^4}\), and take \(Q\) to be the projective geometry on the one-dimensional \(\mathbb F_q\)-subspaces of \(K^2\), in direct sum with free points \(\{e_d:d\in K\}\). For each \((u,v,w,d)\in K^4\), form a block consisting of \(e_d\) and all projective points in the graph of
\[
z\longmapsto uz+vz^q+wz^{q^2}+dz^{q^3}.
\]
For the stated example, present \(K=\mathbb F_2[\theta]\) using the lexicographically first monic irreducible polynomial of degree 32. Omit the blocks with \(d\in\operatorname{span}_{\mathbb F_2}(1,\theta,\ldots,\theta^{25})\). This omits \(2^{26}|K|^3=2^{122}\) blocks.

The independent sets are the \(Q\)-independent sets of size at most four and the \(Q\)-independent five-sets contained in no retained block. To check augmentation, distinct blocks intersect in \(Q\)-rank at most three: the difference polynomial has kernel dimension at most three, or at most two if the blocks share \(e_d\). Hence an independent four-set lies in at most one retained block. It can be augmented by any element of an independent five-set outside that block, or outside its \(Q\)-closure if there is no such block. Augmentation at smaller sizes is inherited from \(Q\).

**Reproducing the inversion.** Use ordinary flat types \((k,l)\) of projective vector dimension \(k\) and free-point count \(l\), with \(k+l\le4\), plus a retained-block type of rank four and the top \(E\) of rank five. Let \(Z(y)_{ij}\) count type-\(j\) flats in a fixed type-\(i\) flat, weighted by \(y^{r_i-r_j}\), with diagonal one. For strictly lower ordinary types \((k,l)\), the count inside \((n,f)\) is \({n\brack k}_q\binom fl\); use \((n,f)=(4,1)\) inside a block. At the top use \((8,q^4)\), subtracting \(N=q^{16}-m\) from type \((4,0)\) and \(N{4\brack3}_q\) from type \((3,1)\), and adding \(N\) block coatoms. These are precisely the rank-four flats replaced by the packing.

With upper types indexing rows, convolution reverses matrix multiplication. Thus Definitions 2.4, 2.8 and 3.1 give
\[
K(z)=Z(-1)Z(-z)^{-1},\qquad
H^*(z)=-\left[\left(\frac{K(z)-zI}{z-1}\right)^{-1}\right]_{E,(0,0)}.
\]
Exact evaluation at \(z=0,-1,2,3,4\) matched the displayed quartic at all five points, determining it since its degree is at most four.

**Omission threshold.** Every omitted block restores the same coatom types, with no double counting. The exact increment in \((a,b,c)\) per omission is
\[
\left(q^6,\quad q^2(3q^4+5q^3+7q^2+5q+2),\quad 2q(q+1)^2(q^2+1)\right).
\]
The fully packed vector has leading terms \((q^{22},\tfrac{17}{2}q^{21},q^{21})\). Consequently, for \(m=\lfloor s q^{31/2}\rfloor\) and fixed \(s>0\),
\[
\lim_{q\to\infty}\frac{b^2-4ac}{q^{43}}=9s^2-4.
\]
For all sufficiently large prime powers \(q\), the quartic therefore has no real zeros when \(0<s<2/3\), and four distinct negative zeros when \(s>2/3\). The explicit certificate above uses \(s=1/4\).
