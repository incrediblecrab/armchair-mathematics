REPORT:

**The length-43 hypothesis holds.** With a split cubic, the exact maximum of \(h(6)+h(7)\) is **6**, below the required 8. Since a tail of at least 8 forces a split cubic, this excludes the two-coprime-cubic branch of a 101-point counterexample at \((d,m,r)=(4,4,20)\). It does not settle the other cubic cases or Conjecture 1.2.

The all-orders computation used 19 shared colon/trace profiles and 18 ordered split identities. For each trace product of degree \(j\), it imposed Macaulay growth on both the profile and its \((j,3,4,4)\) complete-intersection reflection, with strict growth bounds at positive entries from degree 3 onward. At length 43 with \(h(i)=0\) for \(i\ge8\), a tail of 7 was already infeasible. The maximum was 6 with unrestricted labels, with two factors identified, and with all three identified.

A smaller independent enumeration gives the same upper bound. Choose each next factor to maximize its trace length on the current colon. Passing to a further colon can only shrink each remaining trace, so the three selected lengths satisfy \(a\ge b\ge c\) and \(a+b+c=43\). At position \(k=0,1,2\), enumerate one-factor profiles \(q\) bounded by the CI profile \(C=(1,3,6,9,10,9,6,3,1)\), imposing growth on \(q(i)\) and \(C(i)-q(8-i)\), and setting \(q(i)=0\) for \(i+k\ge8\). This leaves **583, 556, 350** profiles respectively. Across **176** sorted length triples, the maximum sum of the three contributions \(q(6-k)+q(7-k)\) is **6**.

The bound for split cubics is attained by an actual quotient, not just a numerical profile:
\[
\kappa[x,y,z,w]/(x,y^3,z^4,w^4,y^2w^3,yz^3w^3).
\]
Its ideal contains the regular sequence \(x^3,y^3,z^4,w^4\). Counting surviving monomials gives \(h=(1,3,6,9,10,8,5,1)\), of length 43 and tail \(5+1=6\). This is a sharp boundary example, **not a counterexample**.
