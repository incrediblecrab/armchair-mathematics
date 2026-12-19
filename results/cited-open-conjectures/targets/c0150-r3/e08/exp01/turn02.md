REPORT:
No counterexample. Swapping \(B,C\) changed the stable principal specialization in **all 69,546,927,063,880 cases** with distinct rooted hosts \(A,D\) through order 17 and distinct rooted endpoints \(B,C\) through order 5. This rules out the proposed construction within those bounds, including trees of order 44. It does not settle Conjecture 2.11.

Deleting the central edge shows that the difference between the two specializations is exactly
\[
\Delta=J(A,B)J(D,C)-J(A,C)J(D,B).
\]
The colorings excluded when the central edge is restored contribute equally before and after the swap: when the roots of \(A,D\) have the same color, both \(B,C\) must avoid that color at their roots.

For each of the 136 endpoint pairs, I compared all 1,011,311 rooted hosts. At \(q=3\bmod 998244353\), **69,629** host pairs tied (466–561 per endpoint pair; 31,980 had hosts of equal order). At \(q=7\bmod 167772161\), **every tie split**: the product of \(\Delta^2\) over those 69,629 pairs was \(139374596\bmod 167772161\). No ratio denominator vanished at either evaluation, and \(D_{44}\) evaluated to \(924769614\) and \(16733256\), respectively. Thus every modular mismatch certifies inequality of the exact rational functions. No pair survived to require an isomorphism test or full polynomial comparison.
