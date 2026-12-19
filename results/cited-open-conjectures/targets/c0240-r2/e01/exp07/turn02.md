```python
from itertools import accumulate, combinations, groupby
from math import comb
import sympy as sp

# Reduce the same two-arc test to a bounded exceptional case.
# On an active arc of length x >= 2, construct zero blocks of length >= 2.
# G bounds each run of ones, including both end runs, and H(x,t) <= 2^(x-G).
def arc(x, t):
    if 2*t >= x:
        return "0"*x, 0
    if t == 1:
        left = (x-2)//2
        return "1"*left + "00" + "1"*(x-2-left), (x-1)//2
    q, rem = divmod(x-2*t, t)
    return "".join("00" + "1"*(q + (j < rem)) for j in range(t)), q + (rem > 0)

checked = 0
for x in range(2, 257):
    H = list(accumulate(comb(x, j) for j in range(x+1)))
    for t in range(1, x+1):
        w, G = arc(x, t)
        assert len(w) == x and w.count("0") <= 2*t
        assert all((len(list(run)) <= G if bit == "1" else len(list(run)) >= 2)
                   for bit, run in groupby(w))
        assert t == 1 or w.startswith("00")
        assert H[t] <= 1 << (x-G)
        checked += 1
print("arc constructions and exact size inequalities checked:", checked)

# All-length induction for the t>=2 size inequality:
# For integer G>=1 it suffices to take the shortest x giving G,
# x=(G+1)t+1. When t increases by 1, append G+1 fair bits.
# The possible gain at old weight t+1 is at most G*C(x,t)/2^(G+1)
# in old-word counts; the loss at old weight t alone is
# (2^(G+1)-G-2)*C(x,t)/2^(G+1), at least the gain.
# Base t=2: H(2G+3,2)=P(G) <= 2^(G+3), by induction on G.
g, u = sp.symbols("g u")
P = sp.expand(1 + (2*g+3) + (2*g+3)*(2*g+2)/2)
slack = sp.expand((2*P - P.subs(g, g+1)).subs(g, u+1))
assert P.subs(g, 1) == 16 and slack == 2*u**2 + 7*u + 3
print("t=2 induction certificate: P(g) =", P, "; 2P(g)-P(g+1) for g=u+1:", slack)

# The remaining unanchored case: one length-d arc allows one omission;
# the other arc is forced or an unrestricted singleton. Write h=n-|B|.
# Every realizable zero pair must fit a translate of C=Z_n\B for validity.
# Fixing one zero gives at most D=1+h(h-1) possible positions for the other.
# Thus d<=D (forced other arc), or n<=D (singleton; ANY pair is realizable).
# For h>=6, D<2^(h-1) by doubling, incompatible with either size screen.
D = lambda h: 1 + h*(h-1)
assert D(6) < 2**5
assert sp.expand((2*(1+g*(g-1))-(1+g*(g+1))).subs(g, u+6)) == u**2+9*u+19
print("forced-other bounds (h, required d >=, required d <=):",
      [(h, 2**h, D(h)) for h in range(1, 6)])

for h in range(1, 6):
    profiles = 0
    minimum_bad = None
    ns = []
    for n in range(max(h+2, 2**(h-1)+1), D(h)+1):
        ns.append(n)
        k = n-h
        for b in range(1, k//2+1):
            a = k-b
            B = [i for i in range(k+1) if i != a]
            translates = [sum(1 << ((i+j) % n) for i in B) for j in range(n)]
            # Omit singleton 0 and split i,j between the two members.
            bad = sum(all((1 | (1 << i) | (1 << j)) & T for T in translates)
                      for i, j in combinations(range(1, n), 2))
            assert bad > 0, (n, B)
            profiles += 1
            minimum_bad = bad if minimum_bad is None else min(minimum_bad, bad)
    print("singleton residual", dict(h=h, n=ns, patterns=profiles,
                                     min_bad_triples=minimum_bad))
```
