```python
from itertools import permutations, product, combinations
from collections import Counter
from math import gcd
import numpy as np

# Independent orbits, at most one group offset per ordered block. Start
# with the quotient that identifies all endpoints in each reached block.
# A reciprocal pair forces some of these identifications to fail.
for n in range(1, 5):
    V = range(n)
    pairs = list(combinations(V, 2))
    perms = list(permutations(V))
    def rename(f, p):
        return tuple(sum(1 << j for j in V if f[p[i]] >> p[j] & 1) for i in V)
    classes = Counter()
    for c in product(range(4), repeat=len(pairs)):
        f = [0]*n
        for (i,j), b in zip(pairs, c):
            if b & 1: f[i] |= 1 << j
            if b & 2: f[j] |= 1 << i
        classes[min(rename(f,p) for p in perms)] += 1

    ys = np.array(sorted((y for y in product(range(5), repeat=n) if gcd(*y)==1),
                         key=lambda y:(max(y),sum(y),y)), dtype=np.int64)
    xs = np.array(sorted(product(range(1,9),repeat=n),
                         key=lambda x:(max(x),sum(x),x)),dtype=np.int64)
    def classify(q):
        w = np.flatnonzero((ys @ q <= 0).all(axis=1))
        if w.size: return False, tuple(map(int,ys[w[0]]))
        w = np.flatnonzero((xs @ q.T > 0).all(axis=1))
        if w.size: return True, tuple(map(int,xs[w[0]]))
        raise AssertionError(("neither certificate found",q))

    stats=Counter()
    for f,m in sorted(classes.items()):
        F = {(i,j) for i in V for j in V if f[i] >> j & 1}
        R = F | {(i,j) for i,k in F for l,j in F if k==l}
        q = np.array([[2*((i,j) in F)-((i,j) in R) for j in V] for i in V],
                     dtype=np.int64)
        hit,_=classify(q)
        if not hit:
            stats['labeled excluded before collisions']+=m
            continue
        stats['labeled requiring collisions']+=m
        # If i<->k and i,k->j, tightness at (i,j) and (k,j) implies
        # g_ij=g_ik*g_kj and g_kj=g_ki*g_ij. Right cancellation forces
        # g_ki*g_ik=1, violating orientation. The common-source argument
        # uses left cancellation instead.
        clauses=set()
        for i,k in pairs:
            if (i,k) not in F or (k,i) not in F: continue
            for j in V:
                for a,b in [((i,j),(k,j)),((j,i),(j,k))]:
                    if a in F and b in F: clauses.add(tuple(sorted((a,b))))
        # Enumerate inclusion-minimal hitting sets. Each real quotient is
        # entrywise <= one matrix obtained by subtracting 1 on such a set.
        cuts={frozenset()}
        for a,b in sorted(clauses):
            cuts={c|{e} for c in cuts for e in (a,b)}
            cuts={c for c in cuts if not any(d<c for d in cuts)}
        assert all(all(a in c or b in c for a,b in clauses) for c in cuts)
        remaining=[]
        for c in sorted(cuts,key=lambda c:(len(c),sorted(c))):
            u=q.copy()
            for i,j in c: u[i,j]-=1
            hit,w=classify(u)
            stats['minimal covers tested (unlabeled bases)']+=1
            if hit: remaining.append((sorted(c),w))
            else: stats['largest dual coefficient on a cut']=max(
                stats['largest dual coefficient on a cut'],max(w))
        if remaining:
            stats['surviving labeled bases']+=m
        print("n",n,"rows",f,"clauses",len(clauses),"minimal covers",len(cuts),
              "strict upper matrices",len(remaining),"first survivor",remaining[:1])
    print("order",n,"classes",len(classes),"census",dict(stats),flush=True)
```
