```python
from collections import Counter
from functools import lru_cache

q, site, limit = 9, 17, 9
states = range(q)
stride = (limit + 1)*site + 1
window_mask = (1 << (site + 1)) - 1
families = [(1,t) for t in states] + [(-2,2)]
first = {f: Counter() for f in families}
hardest = {}
holes, unresolved = [], []

@lru_cache(None)
def H(a,b):
    h = [set() for _ in states]
    for x in range(a+1):
        for y in range(b+1):
            h[(x-y) % q].add(x+y)
    return h

for a in range(site+1):
    for b in range(site-a+1):
        for c in range(site-a-b+1):
            d = site-a-b-c
            caps = (a,b,c,d)
            h,j = H(a,b),H(c,d)
            L = [[sorted({x+y for x in h[s] for y in j[v]})
                  for v in states] for s in states]
            rev = [[sum(1 << (site-ell) for ell in ls) for ls in row] for row in L]
            for g,twists in [(1,list(states)),(-2,[2])]:
                # A length-q ordinary self-loop at u can be inserted any
                # number of times at the same cut of a twisted closed walk.
                pumps = {u for u in states if q in L[(-(1+g)*u) % q][u]}
                assert pumps
                ordinary = [[L[(-v-g*u) % q][v] for v in states] for u in states]
                active = twists[:]
                # reach[v] has a separate bit lane for every starting state.
                reach = [1 << (stride*u) for u in states]
                for n in range(1,limit+1):
                    # win[u][v] has bit site-ell iff an ordinary path from
                    # u to v uses n*q-ell terms in its n-1 steps.
                    win = [[((reach[v] << site) >> (stride*u+n*q)) & window_mask
                            for v in states] for u in states]
                    remaining = []
                    for t in active:
                        cuts = {u for u in states if any(
                            win[u][v] & rev[(-u-t*v) % q][u] for v in states)}
                        if not cuts:
                            holes.append((caps,g,t,n))
                        good = cuts & pumps
                        if good:
                            first[g,t][n] += 1
                            if (g,t) not in hardest or n > hardest[g,t][0]:
                                hardest[g,t] = (n,caps,min(good))
                        else:
                            remaining.append(t)
                    active = remaining
                    if not active or n == limit:
                        break
                    nxt = [0]*q
                    for u in states:
                        for v in states:
                            for ell in ordinary[u][v]:
                                nxt[v] |= reach[u] << ell
                    reach = nxt
                unresolved.extend((caps,g,t) for t in active)

for f in families:
    print("ordinary,twist", f, "first pumpable rank: number of caps",
          dict(sorted(first[f].items())), "latest example (rank,caps,cut)", hardest.get(f))
print("unresolved by rank", limit, len(unresolved), unresolved[:10])
print("actual zero coefficients before first pumpable rank", len(holes), holes[:10])
```
