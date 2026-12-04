```python
from itertools import product
from functools import lru_cache
from collections import Counter

R = 4

@lru_cache(None)
def rows(k, s):
    if not k:
        return [()]
    return [(v,) + t for t in rows(k-1, s) for v in range(s+1)
            if (not t or v <= t[0]) and v + sum(t) <= R]

def initial_test(profile):
    sizes = tuple(s for s, k in enumerate(profile, 1) for _ in range(k))
    V = [a+b+c for a,b,c in product(*(rows(k,s) for s,k in enumerate(profile,1)))
         if sum(a)+sum(b)+sum(c) <= R]
    def canonical(v):
        return tuple(w for s in (1,2,3) for w in
                     sorted(u for u,t in zip(v,sizes) if t == s))
    N = {}
    pin = {}
    for v in V:
        D = Counter()
        for i,(w,s) in enumerate(zip(v,sizes)):
            for step,mult in ((-1,w),(1,s-w)):
                if mult and sum(v)+step <= R:
                    D[canonical(v[:i]+(w+step,)+v[i+1:])] += mult
        N[v] = D
        if sum(w > 0 for w in v) <= 1:
            pin[v] = int(any(w == s for w,s in zip(v,sizes)))
    # Dirac marginals of OR of the block-completion predicates. Consistent on
    # every overlap; admissibility on all four-neighbor stars is a count.
    label = {v:int(any(w == s for w,s in zip(v,sizes))) for v in V}
    dirac = all(sum(m for u,m in D.items() if label[u] != label[v]) <= 3
                for v,D in N.items())
    # Only propagate probability-one events, NOT equality of random labels
    # at different vertices in the same orbit.
    while True:
        new = {}
        def force(u,c):
            if (u in pin and pin[u] != c) or (u in new and new[u] != c):
                return False
            if u not in pin: new[u] = c
            return True
        for v,D in N.items():
            n = [sum(m for u,m in D.items() if pin.get(u) == c) for c in [0,1]]
            for c in [0,1]:
                if n[c] >= 4 and not force(v,c):
                    return "star contradiction"
            if v in pin and n[1-pin[v]] == 3:
                for u in D:
                    if u not in pin and not force(u,pin[v]):
                        return "star contradiction"
        if not new: break
        pin.update(new)
    return "Dirac feasible" if dirac else "needs LP"

for p in range(4):
    print("singles",p,"; (#pairs, radius-four result):",
          [(q,initial_test((p,q,10-p-q))) for q in range(11-p)])
```
