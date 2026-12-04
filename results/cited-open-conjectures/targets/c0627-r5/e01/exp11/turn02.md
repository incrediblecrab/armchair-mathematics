REPORT:

**The affine-pair hypothesis is ruled out for every \(q=3^a\).** At \(q=3,\ k=r=6\), exact indexed-subsequence counts for all \(2^6 3^6=46{,}656\) parameter tuples gave
\[
99{,}812\le N_{18}(A\,f(A))\le146{,}318.
\]
The minimum occurred only at \(c=(1,1,2,2,2,1)\), \(w=(1,0,2,0,0,0)\).

**A uniform certificate explains why the count never vanishes.** Represent \(c_1,c_2\) by integers in \(\{1,\ldots,q-1\}\). If \(c_1=1\), set \(s=2,\ d=1\); otherwise let \(s\) be the least positive inverse of \(c_1\bmod q\) and set \(d=0\). Then \(2\le s\le q-1\) and \(c_1s-1\equiv d\pmod q\).

Start with all of \(A\) and change these multiplicities:

| Operation | Types, in order | Multiplicities |
|---|---|---|
| Remove from \(A\) | \(0,e_1,e_2\) | \(c_2-d,\ d,\ q-c_2\) |
| Add from \(f(A)\) | \(f(0),f(e_1),f(e_2)\) | \(q+1-s,\ s,\ q-1\) |

Every multiplicity is between \(0\) and \(q-1\). This removes \(q\) terms and adds \(2q\), taking the length from \(2q^2-q\) to \(2q^2=kq\). The added terms sum to
\[
2qw+(c_1s+q-1)e_1+(q-1)c_2e_2
= d e_1-c_2e_2,
\]
exactly the sum removed. Since \(A\) has sum zero, the resulting subsequence has sum zero for every \(w\) and every choice of the remaining diagonal entries.

The certificate was also checked computationally for every leading pair \((c_1,c_2)\) at \(q=3,9,27,81,243\). Thus this entire family is consistent with Conjecture 1.1; it gives no counterexample and does not settle the conjecture outside the family.
