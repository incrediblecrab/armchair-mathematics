**The statement is false for \(G=S_3\times C_5\).** The first hypothesis’s free-join method works. In fact, a triangular prism gives an explicit substitute for the cited Example 9.1, so the certificate does not depend on identifying that example from memory.

**Construction.** Write \(*\) for the join in the direct sum of homogenized lattices, with heights added. Its equivariant numerator is the product of the two numerators: the height-\(k\) lattice-point representation is the convolution of the two graded representations, and the determinant factors multiply.

Let \(T=\operatorname{conv}(e_1,e_2,e_3)\times[0,1]\) be the triangular prism, with \(S_3\) permuting the three simplex coordinates. Set
\[
Q'=T*[0,2]*\operatorname{conv}\bigl((1,0),(0,1),(-1,-1)\bigr),
\]
using the standard lattices and trivial actions on the last two factors. Let \(C_5=\langle z\rangle\) act trivially on \(Q'\).

Take \(R=\operatorname{conv}(2e_1,\ldots,2e_{10})\) in the lattice of integer vectors with even sum in each of two five-coordinate blocks, with height half the total sum. Let \(z\) rotate both blocks, and let odd permutations in \(S_3\) exchange them. **The counterexample is \(P=Q'*R\).**

**Effectiveness certificate.** At the identity, a transposition, and a three-cycle, the fixed-point counts for \(kT\) are respectively
\[
(k+1)\binom{k+2}{2},\qquad (k+1)(\lfloor k/2\rfloor+1),\qquad
(k+1)\mathbf1_{3\mid k}.
\]
Multiplying their series by the respective homogeneous determinants gives the three prism numerators
\[
1+2t,\qquad \frac{1+t+2t^2}{1+t},\qquad
\frac{1+2t^3}{1+t+t^2}.
\]
The segment and triangle contribute \(1+t\) and \(1+t+t^2\). Thus the numerator \(A\) of \(Q'\), in degrees \(0\) through \(4\), has the following multiplicities in the order (trivial, sign, standard):
\[
(1,0,0),\quad(2,0,1),\quad(3,-1,2),\quad(3,0,1),\quad(2,0,0).
\]

The numerator \(B\) of \(R\) counts its half-open parallelepiped points: pairs of even subsets \((U,V)\) of the five positions, in degree \((|U|+|V|)/2\). Their count polynomial is \((1+10t+5t^2)^2\); the block-swap fixes precisely \(U=V\), giving \(1+10t^2+5t^4\). No nonempty pair is fixed by a nonidentity rotation, even when composed with the swap, since the rotation and swap have coprime orders. Consequently \(B_0\) is trivial and, **for each** \(C_5\) character, the (trivial, sign) multiplicities \((u,v)\) in degrees \(1,2,3,4\) are
\[
(2,2),\quad(12,10),\quad(10,10),\quad(3,2).
\]
For these pairs the multiplicities in \(A_2B_j\) are \(3u-v,\ 3v-u,\ 2(u+v)\), all nonnegative. The sole remaining deficit is one sign in \(A_2B_0\); in the same degree and trivial \(C_5\) component, \(A_1B_1\) supplies four signs. All other products are effective. This proves graded effectiveness of \(AB\).

**Nonpermutation certificate.** Only the empty pair contributes to \(B(1)(g,z)\), so the volume of \(P\) on \((e,z),((12),z),((123),z)\) is respectively **\(18,12,6\)**, from \(A(1)\). If the volume were the character of a \(G\)-set \(X\), these would be the character values of the \(S_3\)-set \(X^z\): a point is fixed by \((g,z)\) exactly when it is fixed by both factors. But the resulting sign multiplicity is
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1.
\]
Thus no such \(X\) exists.

For the other two hypotheses, the classical tools are **divisor Möbius inversion** on cyclic orbit sizes for \(C_{12}\), and **Frobenius reciprocity** for \((C_2)^4\): the character of \(G/H\) contains exactly the characters in \(H^\perp\), each once. Both proposed obstruction tests therefore have a sound basis, independently of whether those families yield examples. Pre-paper sources for the underlying techniques include Beck–Robins, *Computing the Continuous Discretely*, for lattice-point generating functions, and Serre, *Linear Representations of Finite Groups*, for character theory; I am not attributing this counterexample to either source.
