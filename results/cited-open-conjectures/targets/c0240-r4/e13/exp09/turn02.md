REPORT:
No counterexample. For every \(k\ge2\) with \(7\nmid k\), the exact maximum in the proposed 21-shift construction is \(32(z+7)^3=2^{9k+5}\), where \(z=2^{3k}-7\). Only the 21 principal families attain it. At \(k=2\), this is \(8{,}388{,}608\) sets in \(\mathbb Z/42\), of density \(2^{-19}=2^{-|B|}\).

I enumerated the subholes of all 21 base blocks, obtaining 254,136 distinct profiles and 3,543 distinct witness masks. A profile with \(j\) full rows represents exactly \(z^j\) holes: each of the seven proper three-point row profiles has one preimage, and all other row subsets map to the full profile. Two profiles have a common tested shift exactly when their masks meet.

A clique containing a singleton mask is confined to its principal family, whose holes are all subsets of the corresponding translated block. For every other clique, the following bounds certify a strict loss without enumerating its members individually. Call a mask *high* if it represents any profile with at least two full rows. With no high mask, I summed all nonsingleton, non-high masks. With a high mask \(h\) in the clique, I summed all nonsingleton masks meeting \(h\). Write \(U\) for the resulting upper-bound polynomial and \(u=z-57\).

| Clique case | \(U(57)\) | Coefficients of \(32(z+7)^3-U(z)\) in \(1,u,u^2,u^3\) |
|---|---:|---|
| No high mask | 428,695 | \(7{,}959{,}913,\ 386{,}300,\ 6{,}144,\ 32\) |
| High mask of size 2 (21 choices) | 2,686,750 | \(5{,}701{,}858,\ 269{,}294,\ 4{,}224,\ 22\) |
| High mask of size 3 (7 choices) | 2,719,405 | \(5{,}669{,}203,\ 268{,}773,\ 4{,}224,\ 22\) |

These exhaust the high masks among nonsingletons. Every gap has positive coefficients and \(u\ge0\) starting at \(k=2\), so further inflation only increases the certified deficit. This rules out the proposed construction, not families using shifts outside the tested 21; it does not resolve the general conjecture.
