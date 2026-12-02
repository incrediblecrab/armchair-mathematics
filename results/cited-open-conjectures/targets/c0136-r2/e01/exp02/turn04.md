REPORT:

**No counterexample.** For \(q=5^k\), \(g=2q\), the proposed witness \(I_q=\langle\tau_2^q\tau_{5q-2}\rangle_{2q}\) satisfies
\[
5^q I_q\equiv 2\pmod 5.
\]
It attains the Liu–Xu exponent \(q\), not the Hodge exponent \(q+(q-1)/4\).

| \(k\) | \(g\) | Largest degree | \(\nu_5(\operatorname{denom} I_q)\) | \(5^q I_q\bmod 5\) | \(\nu_5(\widehat D_g)\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 10 | 23 | 5 | 2 | 6 |
| 2 | 50 | 123 | 25 | 2 | 31 |
| 3 | 250 | 623 | 125 | 2 | 156 |

These rows were computed by exact rational KdV recursion. At genus 10, an independent DVV computation gave
\[
I_5=\frac{1397337221}{594406696550400000}.
\]
Enumerating all 3,010 partitions of \(\sum_i(a_i-1)=27\) gave \(D_{10}=715999613681555646028185600000\), with \(\nu_5(D_{10})=5\).

**Exact certificate for arbitrary \(k\).** In Buryak’s Gaussian formula from the notes, a genus-\(2q\) term has \(b+\sum h_i=2q\). Its scalar denominator exponent is at most
\[
\nu_5(b!)+\sum_i\nu_5((2h_i+1)!)\le q-b/4.
\]
The polynomial divisions are by primitive polynomials, so they introduce no factor of 5. This gives \(\nu_5(D_{2q})\le q\), using (16) for one mark. After multiplication by \(5^q\), Legendre’s digit-sum formula shows that only \(b=0\) and \(2h_i+1=5^{j_i}\) can survive. It remains to check cancellation for the witness.

Write \(\Delta_{ij}=a_ix_j-a_jx_i\) for the determinants in the Gaussian formula. In its ordered numerator, a surviving factor for a new mark \(j\) contains \((\sum_{i\text{ earlier}}\Delta_{ij})^{5^s}\). Modulo 5 this is \(\sum_i\Delta_{ij}^{5^s}\): choosing one term chooses a parent for \(j\), hence a rooted tree. With \(y_i=a_i/x_i\), summing the chain denominators over the orders compatible with that tree gives \(\prod_{i\to j}(y_i-y_j)^{-1}\). This identity follows by inserting a leaf in every position after its parent and telescoping. Thus each edge contributes a power \(\Delta_{ij}^{5^s-1}\), with the remaining vertex factor \(\prod_i x_i^{\deg(i)-1}\).

The Gaussian moment of \(a_i^m\) vanishes modulo 5 for every \(m\ge5\): odd moments vanish, and even ones contain \(5\) in \((m-1)!!\). Hence an edge power \(5^s-1\ge24\) contributes nothing. The only remaining edge powers are 0 and 4. A power-4 edge uses \(h_i=2\); since the tree has \(q\) edges and \(\sum h_i=2q\), **every edge must have power 4**, with scaled coefficient \(c=5/(2^4\,5!)=1/384\).

At a vertex of degree \(\delta\), let \(A\) be its auxiliary \(a_i\)-exponent. After Gaussian evaluation its \(x_i\)-degree is \(5\delta-1-A/2\), with \(A\in\{0,2,4\}\). The minimum is 2, attained only at a leaf with \(A=4\). Thus all \(q\) degree-2 marks must be leaves: **only the star centered at the distinguished mark contributes**. The final division by \(\sum x_i\) supplies \(x_{\rm center}^{-1}\), since every leaf is already at its minimum degree. Each leaf contributes its fourth moment \(3x_i^2\), giving
\[
5^q I_q\equiv (3c)^q=(1/128)^q\equiv 2^q\equiv 2\pmod5.
\]

So \(\nu_5(D_{2\cdot5^k})=5^k\) throughout the tested family. The growing Hodge excess is real, but it does not yield a counterexample to (iii).
