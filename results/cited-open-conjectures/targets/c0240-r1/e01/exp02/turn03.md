```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import reduce, lru_cache
from operator import and_, or_
from math import gcd
import numpy as np

# If the seven offsets lie in a coset of a subgroup H, absorb the common
# shift into B. Projecting a family member onto each H-coset gives a
# member of the Fano family for that slice of B. Hence N <= product N_slice,
# whereas 2^|D| = product 2^|D_slice|. Test all slices, not just intervals
# or block prefixes: a negative result then applies in arbitrarily large G.
V = tuple(range(7))
L = tuple((i, (i+1)%7, (i+3)%7) for i in V)
planes = {}
for p in permutations(V):
    key = tuple(sorted(sum(1 << p[j] for j in I) for I in L))
    planes.setdefault(key, p)
assert len(planes) == 30

def rot(D, t, n):
    return ((D << t) & ((1 << n)-1)) | (D >> (n-t))

def cert(n, D, t):
    A = [rot(D,j,n) for j in t]
    def f(I):
        return 1 << reduce(and_, (A[j] for j in I)).bit_count()
    blocks = [[f(I) for I in L],
              [f(set(V)-set(uv)) for uv in combinations(V,2)],
              [f(set(V)-{u}) for u in V], [f(V)]]
    N = sum(c*sum(b) for c,b in zip((1,-1,3,-6),blocks))
    C = [reduce(and_, (A[j] for j in I)) for I in L]
    direct = sum(any(x & ~z == 0 for z in C) for x in range(1 << n))
    assert N == direct
    runs = [(i, next(h for h in range(1,n+1) if not (D >> ((i+h)%n))&1))
            for i in range(n) if (D >> i)&1 and not (D >> ((i-1)%n))&1]
    return dict(n=n, D_runs_start_length=runs, offsets=t, terms=blocks,
                N=N, target=1 << D.bit_count())

seed = cert(7,81,V)
assert seed["N"] == seed["target"] == 8
print("seed",seed,flush=True)

# Patterns are indexed by the k distinct translates actually used.
# If their minimal branch witness sets have a common label, their union
# lies in that one star, including when some offsets coincide.
patterns = {}
for k in range(1,8):
    cat = {}
    for extra in combinations_with_replacement(range(k),7-k):
        labels = sorted(tuple(range(k))+extra)
        for p in planes.values():
            b = tuple(labels[v] for v in p)
            images = {reduce(or_, (1 << b[j] for j in I)) for I in L}
            H = tuple(sorted(x for x in images if not any(
                y != x and y & x == y for y in images)))
            if H in cat or reduce(and_,H):
                continue
            assert min(z.bit_count() for z in H) >= 2
            weights = {}
            for r in range(1,len(H)+1):
                for I in combinations(H,r):
                    u = reduce(or_,I)
                    weights[u] = weights.get(u,0) + (1 if r%2 else -1)
            cat[H] = (b,tuple((u,c) for u,c in weights.items() if c))
    patterns[k] = tuple((H,b,w) for H,(b,w) in cat.items())

@lru_cache(None)
def tables(p,k):
    seen,T = set(),[]
    for tail in combinations(range(1,p),k-1):
        row = (0,)+tail
        z = sum(1 << t for t in row)
        if z not in seen:
            T.append(row)
            seen.update(rot(z,t,p) for t in range(p))
    T = np.array(T,dtype=np.int32)
    pos = 1 << T
    idx = np.zeros((1 << k,len(T)),dtype=np.int32)
    for j in range(k):
        s = 1 << j
        idx[s:2*s] = idx[:s] | pos[:,j]
    return T,idx

def complements(n):
    seen = bytearray(1 << n)
    units = [u for u in range(1,n) if gcd(u,n)==1]
    for D in range(1,(1 << n)-1):
        if seen[D]:
            continue
        bits = [j for j in range(n) if D & (1 << j)]
        for u in units:
            E = sum(1 << (u*j%n) for j in bits)
            for t in range(n):
                seen[rot(E,t,n)] = 1
        yield D

limit = 18
pc = np.array([i.bit_count() for i in range(1 << limit)],dtype=np.int32)
print("order, nonconstant D orbits, non-common-witness configurations, "
      "unpruned, ties by effective k=3..7",flush=True)
for n in range(1,limit+1):
    orbits = tested = live = 0
    ties = [0]*8
    for D in complements(n):
        orbits += 1
        R = [rot(D,j,n) for j in range(n)]
        p = next((j for j in range(1,n) if R[j]==D),n)
        ks = range(3,min(7,p)+1)
        if p < 3:
            continue
        target = 1 << D.bit_count()
        tested += sum(len(patterns[k])*len(tables(p,k)[0]) for k in ks)
        # Every non-common-witness branch uses >=2 distinct translates.
        if max(8*(1 << (D & R[j]).bit_count()) for j in range(1,p)) <= target:
            continue
        a = np.empty(1 << p,dtype=np.int32)
        a[0] = (1 << n)-1
        for j in range(p):
            s = 1 << j
            a[s:2*s] = a[:s] & R[j]
        f = 1 << pc[a]
        for k in ks:
            T,idx = tables(p,k)
            F = f[idx]
            for H,b,weights in patterns[k]:
                ix = np.flatnonzero(8*np.maximum.reduce([F[z] for z in H]) > target)
                if not len(ix):
                    continue
                live += len(ix)
                N = sum(c*F[z,ix] for z,c in weights)
                win = np.flatnonzero(N > target)
                if len(win):
                    t = tuple(int(T[ix[win[0]],v]) for v in b)
                    out = cert(n,D,t)
                    assert out["N"] == N[win[0]] > out["target"]
                    print("COUNTEREXAMPLE",out,flush=True)
                    raise SystemExit
                ties[k] += int(np.count_nonzero(N == target))
    print(n,orbits,tested,live,ties[3:],flush=True)
print("No Fano-line counterexample for any ambient n when the offset "
      "differences generate a subgroup of order at most",limit,flush=True)
```
