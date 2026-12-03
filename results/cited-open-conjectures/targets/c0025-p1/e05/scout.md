**None of the ten proposed actions is a counterexample.** In each case, one can count a disjoint family of derangements whose mass already exceeds \(89/325\). These exclusions support the inequality in the tested cases; they do not settle Question 2.24 in general. The references below supply the counting techniques, not the numerical conclusions.

### 1. Symplectic groups on nondegenerate planes

G. E. Wall’s *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963) gives the primary decomposition and centralizers. Combined with Steinberg’s count of unipotent elements, it gives a short exact subtotal without constructing characteristic-two symplectic class representatives.

Put \(f=X^2+X+1\), and let \(c_k\) be the proportion in \(\operatorname{Sp}(2k,2)\) with neither \(X-1\) nor \(f\) in the characteristic polynomial. Count these elements, and also those with no \(X-1\) part whose entire \(f\)-primary part is a single cyclic block \(f^2\) or \(f^3\). **All three families are derangements:** without eigenvalue \(1\), an invariant nondegenerate plane would be an \(f\)-summand, since its orthogonal complement is invariant. A cyclic \(f^j\) block for \(j>1\) has no such summand.

The exact subtotal is
\[
D_m=c_m+\frac{c_{m-2}}6+\frac{c_{m-3}}{12}.
\]
Indeed, the semisimple \(f\)-part in dimension \(2j\) has centralizer \(U(j,2)\), and a regular unipotent in that centralizer has centralizer order \(3\cdot2^{j-1}\).

For reproducible rational arithmetic, set \(a_0=b_0=c_0=1\) and use
\[
a_i=\frac{2^{2i-1}a_{i-1}}{4^i-1},\qquad
b_i=\frac{2^{i-1}b_{i-1}}{2^i-(-1)^i},\qquad
\sum_{i+j+h=k}a_i b_j c_h=1.
\]
Here \(a_i,b_j\) are the unipotent proportions in \(\operatorname{Sp}(2i,2)\) and \(U(j,2)\); the convolution counts the unique orthogonal decomposition into the two primary parts and the remainder. It gives \(c_2=1/5,\ c_3=16/63,\ c_4=101/425\), and \(c_k>9/40\) for \(3\le k\le8\). Thus for **each of \(m=5,6,7,8\)**,
\[
\delta(G)\ \ge D_m>\frac9{40}+\frac15\left(\frac16+\frac1{12}\right)
=\frac{11}{40}>\frac{89}{325}.
\]

### 2. Unitary groups on frames

The relevant construction is the cyclic unitary torus, as in Carter’s *Finite Groups of Lie Type* (1985). A frame stabilizer is monomial, so its order has no prime divisor \(r>n\) for these degrees. It suffices to count elements whose order has such a divisor.

| \(n\) | Torus block dimension and forbidden prime \((d,r)\) | Exact derangement subtotal |
|---|---|---|
| 6 | \((5,11),(6,7)\) | \(2/11+1/7=25/77\) |
| 9 | \((5,11),(7,43)\) | \(2/11+6/43\) |
| 12 | \((7,43),(9,19),(11,683)\) | \(6/43+2/19+62/683\) |

For each odd \(d\) listed, \(\operatorname{ord}_r(4)=d\), and \(r\) divides \(2^d+1\) exactly once. Thus a fraction \(1-1/r\) of the cyclic torus parameters give an irreducible block, with \(d\) parameters per class. Its mass is \((1-1/r)/d\). The nonzero-dimensional complement realizes every determinant, so this mass is unchanged in \(SU\). The blocks counted in each row are disjoint because each uses more than half the dimension.

For the exceptional entry \((6,7)\), the torus of order \(63\) has determinant-one part of order \(21\). Its 18 parameters of order divisible by \(7\) are regular, in orbits of six under \(t\mapsto t^{-2}\). Their mass in \(SU\) is therefore \((18/6)(3/63)=1/7\). Every row exceeds \(89/325\), and passing to \(PSU\) preserves the proportions.

### 3. Alternating groups on affine structures

Fripertinger’s *Cycle indices of linear, affine and projective groups* (1997) is a source for a full cycle-type calculation. For exclusion, **prime divisors of the affine group order already suffice**. Each length \(k\) below has a prime divisor absent from \(|\operatorname{AGL}(d,p)|\), so no permutation with a \(k\)-cycle can fix an affine structure.

| \(n\) | Disjoint forbidden cycle lengths \(K\) | Exact derangement subtotal |
|---|---|---|
| 25 | \(13,14,17,19,21\) | \(\sum_{k\in K}1/k\) |
| 27 | \(14,15,17,19,20\) | \(\sum_{k\in K}1/k\) |
| 32 | \(17,19,22,23,26,29\) | \(\sum_{k\in K}1/k+2/(11\cdot21)\) |

Every listed length satisfies \(n/2<k\le n-2\). Hence its mass in \(A_n\) is exactly \(1/k\): the remaining letters balance parity, and two listed cycles cannot coexist. The extra term for \(n=32\) is type \((11,21)\), disjoint from the listed lengths and forbidden because \(11\nmid|\operatorname{AGL}(5,2)|\). **Both** split halves are derangements, giving \(2/(11\cdot21)\). With that term included, all three exact subtotals exceed \(89/325\).
