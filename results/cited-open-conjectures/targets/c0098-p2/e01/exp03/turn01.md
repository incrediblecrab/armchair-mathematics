```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from math import comb, prod
import numpy as np
from sympy import primitive_root

def normalize(v, p):
    a = pow(next(x % p for x in v if x % p), -1, p)
    return tuple(x * a % p for x in v)

def label_representatives(p, k):
    # u -> a*u+b is induced by an invertible linear map on (1,u,u^2).
    unseen = set(combinations(range(2, p), k - 2))
    while unseen:
        u = (0, 1) + unseen.pop()
        for a, b in permutations(u, 2):
            inv = pow((b - a) % p, -1, p)
            unseen.discard(tuple(sorted((x-a)*inv % p for x in u if x not in (a,b))))
        yield u

def intersections(p, u, log):
    k = len(u)
    lines = {(i,j): (u[i]*u[j] % p, (-u[i]-u[j]) % p)
             for i,j in combinations(range(k), 2)}  # AX+BY+Z=0
    at = defaultdict(set)
    for a,b,c,d in combinations(range(k), 4):
        for e,f in [((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))]:
            A,B = lines[e]
            C,E = lines[f]
            P = normalize((B-E, C-A, A*E-B*C), p)
            at[P].update((e,f))
    tests = []
    for (X,Y,Z), edges in at.items():
        row = []
        for i,j in edges:
            n, d = (Y-u[i]*X) % p, (Y-u[j]*X) % p
            assert n and d
            # log_g(r) mod k encodes r^h in the order-k subgroup.
            row.append((i,j,(log[n]-log[d]) % k))
        tests.append(row)
    return tests

def direct(p, u, ex, g):
    k, h = len(u), (p-1)//len(u)
    c = [pow(g, a, p) for a in ex]
    S = [(0,0,0)]
    for x,a in zip(u,c):
        for j in range(h):
            t = a * pow(g,k*j,p) % p
            S.append((t,t*x % p,t*x*x % p))
    det = prod(c[:3]) * prod(u[j]-u[i] for i,j in combinations(range(3),2)) % p
    assert len(set(S)) == p and det
    hits = Counter(normalize(tuple(y-x for x,y in zip(A,B)),p)
                   for A,B in combinations(S,2))
    return len(hits), det, dict(sorted(Counter(hits.values()).items()))

for k, primes in [(3,[7,13,19]), (4,[5,13,17,29,37,41]), (6,[7,13,19,31])]:
    for p in primes:
        h, g = (p-1)//k, int(primitive_root(p))
        log = {pow(g,t,p):t for t in range(p-1)}
        # A common nonzero dilation allows c_0=1 without changing any direction.
        ex = np.zeros((k,k**(k-1)),dtype=np.int16)
        ex[1:] = np.indices((k,)*(k-1),dtype=np.int16).reshape(k-1,-1)
        masks = {(i,j,t): ((ex[j]-ex[i]) % k == t)
                 for i,j in combinations(range(k),2) for t in range(k)}
        best, max_full, nrep = p*p+1, 0, 0
        for u in label_representatives(p,k):
            nrep += 1
            rows = intersections(p,u,log)
            if k % 2 == 0:
                full = sum(len(r) == k//2 for r in rows)
                assert full <= (k-1)*(k-3)
                max_full = max(max_full,full)
            D = np.full(ex.shape[1], k+h*comb(k,2), dtype=np.int16)
            for row in rows:
                if len(row) == 2:
                    D -= masks[row[0]] & masks[row[1]]
                else:
                    m = np.sum([masks[t] for t in row], axis=0, dtype=np.int16)
                    D -= np.maximum(m-1,0)
            i = int(D.argmin())
            if int(D[i]) < best:
                best = int(D[i])
                witness = (u,tuple(map(int,ex[:,i])))
        direct_D, det, hist = direct(p,*witness,g)
        assert direct_D == best
        print(f"p={p} k={k} h={h} label_orbits={nrep} "
              f"assignments_tested={nrep*ex.shape[1]} minD={best} excess_over_p={best-p} "
              f"max_geometric_full_centers={max_full if k%2==0 else '-'} "
              f"g={g} (u,log_g_c)={witness} det={det} "
              f"pair_multiplicity_hist={hist}", flush=True)
```
