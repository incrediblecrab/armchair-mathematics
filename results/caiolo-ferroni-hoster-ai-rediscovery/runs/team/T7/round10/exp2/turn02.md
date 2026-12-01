```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
import numpy as np

P = tuple(product(range(3), repeat=2))
A = ((0,0),(0,1),(1,0),(1,1),(2,0))
B = ((0,0),(0,1),(0,2),(1,0),(2,0))
GL = [g for g in product(range(3), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % 3]
def twist(S,g):
    a,b,c,d = g
    return tuple(sorted(((a*x+b*y)%3,(c*x+d*y)%3) for x,y in S))

def full_directions(S):
    pts = set(S)
    return {(u,v) for u,v in ((1,0),(0,1),(1,1),(1,2))
            if any(all(((x+k*u)%3,(y+k*v)%3) in pts for k in (1,2)) for x,y in S)}

line = [(1,0,0,0),(0,1,0,0),(1,1,0,0),(1,2,0,0)]
ambient = line + [p+(1,0) for p in P] + [p+(0,1) for p in P]
def columns(U,V):
    return tuple(range(4)) + tuple(4+P.index(p) for p in U) + tuple(13+P.index(p) for p in V)

@lru_cache(None)
def independent(ids):
    basis = {}
    for i in ids:
        v = list(ambient[i])
        for h in range(4):
            c = v[h] % 3
            if c:
                if h not in basis:
                    basis[h] = [(c*z)%3 for z in v]
                    break
                v = [(z-c*w)%3 for z,w in zip(v,basis[h])]
        else:
            return False
    return True

key_counts = Counter()
constants = defaultdict(set)
examples = {}
for i,U in enumerate((A,B)):
    for j,V in enumerate((A,B)):
        for g in GL:
            W = twist(V,g)
            key = i,j,len(full_directions(U) & full_directions(W))
            ids = columns(U,W)
            # M is rank ten on fourteen elements. Its top Möbius number
            # is the alternating independent-set count of N by complementation.
            c0 = sum((-1)**k * sum(independent(s) for s in combinations(ids,k))
                     for k in range(5))
            constants[key].add(c0)
            key_counts[key] += 1
            examples.setdefault(key,(ids,g))

def flag_gamma(ids):
    n = len(ids)
    m = 1 << n
    masks = np.arange(m)
    pop = np.fromiter((i.bit_count() for i in range(m)),np.int16)
    rn = np.zeros(m,dtype=np.int16)
    for k in range(1,5):
        for s in combinations(range(n),k):
            if independent(tuple(ids[h] for h in s)):
                rn[sum(1<<h for h in s)] = k
    for bit in range(n):
        h = 1<<bit
        v = rn.reshape(-1,2*h)
        np.maximum(v[:,h:],v[:,:h],out=v[:,h:])
    rm = pop - 4 + rn[::-1]
    flat = np.ones(m,dtype=bool)
    for h in (1<<i for i in range(n)):
        flat &= ((masks & h)!=0) | (rm[masks|h]>rm)
    levels = [masks[flat & (rm==k)] for k in range(11)]
    assert levels[0].tolist()==[0] and levels[-1].tolist()==[m-1]

    f = [0]*512
    f[0] = 1
    def flags(first,S,below):
        for k in range(first,10):
            T = S | (1<<(k-1))
            L = levels[k]
            counts = below[L]
            f[T] = int(counts.sum())
            if k<9:
                z = np.zeros(m,dtype=np.int64)
                z[L] = counts
                for bit in range(n):
                    h = 1<<bit
                    v = z.reshape(-1,2*h)
                    v[:,h:] += v[:,:h]
                flags(k+1,T,z)
    flags(1,0,np.ones(m,dtype=np.int64))
    beta = f.copy()
    for bit in range(9):
        for s in range(512):
            if s & (1<<bit):
                beta[s] -= beta[s^(1<<bit)]
    assert min(beta)>=0
    return tuple(sum(beta[511^s] for s in range(256)
                     if not (s & (s<<1)) and s.bit_count()==k) for k in range(5))

for key in sorted(key_counts):
    ids,g = examples[key]
    G = flag_gamma(ids)
    assert constants[key]=={G[0]}
    print("pair,aligned",key,"twists",key_counts[key],"example g",g,"flag G",G,flush=True)
```
