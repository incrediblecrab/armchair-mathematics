REPORT:
**No counterexample: neither parameter produced a nonmedial latin quandle.** Every latin table that passed right distributivity had \(f(t)=at\bmod n\).

| \((n,h)\) | Permutations tested | Latin tables | Right-distributive latin tables | Medial | Nonmedial |
|---|---:|---:|---:|---:|---:|
| \((51,5)\) | 49,152 | 4,229 | 15 | 15 | 0 |
| \((57,2)\) | 69,984 | 6,155 | 17 | 17 | 0 |

The enumeration was exhaustive: multiplication by \(h\) has three nonzero cycles of the same length \(L\) and one of length 2, giving \(3!\,L^3\cdot2\) commuting permutations fixing 0, with \(L=16,18\) respectively. Translation symmetry reduced the exact right-distributivity and mediality checks to fixing the last argument at 0.

The surviving tables were exactly \(x*y=ax+(1-a)y\bmod n\) with \(\gcd(a(a-1),n)=1\). Thus there were **no eligible tables** on which to enumerate signed trades. This rules out the proposed construction for both parameters, not the finite-latin conjecture.
