```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import base64, zlib
import numpy as np
import networkx as nx
import sympy as sp
from collections import defaultdict, Counter
from itertools import combinations, combinations_with_replacement, permutations

def census(q):
    t = q+4
    E = list(combinations(range(q),2))
    N = 1 << len(E)
    full = (1 << N)-1
    Q = 1 << q
    cl = [full]*Q
    for i,(a,b) in enumerate(E):
        k = 1 << i
        col = full//((1 << (2*k))-1)*(((1 << k)-1) << k)
        for S in range(Q):
            if (S >> a) & (S >> b) & 1:
                cl[S] &= col
    perms = list(permutations(range(4)))
    aut = [[sum(1 << p[i] for i in range(4) if j >> i & 1)
            for j in range(15)] for p in perms]
    seen, groups, reps = set(),defaultdict(list),[]
    for m in combinations_with_replacement(range(15),q):
        if m in seen:
            continue
        seen.update(tuple(sorted(p[j] for j in m)) for p in aut)
        u = [15]*Q
        live = full
        for S in range(1,Q):
            bit = S & -S
            u[S] = u[S^bit] & m[bit.bit_length()-1]
            if S.bit_count()+u[S].bit_count() >= 5:
                live &= ~cl[S]
        if not live:
            continue
        def obs(r):
            k = r.bit_count()
            d = [cl[S] if S.bit_count() <= k+1 and
                 S.bit_count()+(r & u[S]).bit_count() > k else 0
                 for S in range(Q)]
            for j in range(q):
                b = 1 << j
                for a in range(0,Q,2*b):
                    for i in range(a,a+b):
                        d[i+b] |= d[i]
            return d
        for r in (1,2,4,8,3,5,9):
            red,blue = obs(r),obs(15^r)
            for S in range(Q):
                live &= red[S] | blue[Q-1-S]
                if not live:
                    break
            if not live:
                break
        if not live:
            continue
        A = np.zeros((t,t),dtype=np.int64)
        A[:4,:4] = 1-np.eye(4,dtype=np.int64)
        for j,v in enumerate(m):
            A[4+j,:4] = A[:4,4+j] = (v >> np.arange(4)) & 1
        while live:
            b = live & -live
            live ^= b
            h = b.bit_length()-1
            for i,(a,c) in enumerate(E):
                A[4+a,4+c] = A[4+c,4+a] = (h >> i) & 1
            deg = A.sum(axis=1)
            key = tuple(sorted((int(deg[i]),tuple(sorted(deg[A[i]!=0].tolist())))
                               for i in range(t)))
            g = nx.from_numpy_array(A)
            if not any(nx.is_isomorphic(g,g0) for g0 in groups[key]):
                groups[key].append(g)
                reps.append(A.copy())
    return reps

def mask(A):
    return sum(int(A[i,j]) << k for k,(i,j) in
               enumerate(combinations(range(len(A)),2)))

def chrom(A):
    n = len(A)
    for k in range(4,n+1):
        col = [0,1,2,3]+[-1]*(n-4)
        def dfs():
            opt = None
            for i in range(4,n):
                if col[i] == -1:
                    colors = set(range(k))-{col[j] for j in range(n) if A[i,j]}
                    if not colors:
                        return False
                    if opt is None or len(colors) < len(opt[1]):
                        opt = i,colors
            if opt is None:
                return True
            i,colors = opt
            for a in colors:
                col[i] = a
                if dfs():
                    return True
            col[i] = -1
            return False
        if dfs():
            return k

# Certify a + b*x + c*x^2 >= 0 throughout [l/d,r/d].
def covers(q,l,r,d):
    a,b,c = q
    if min(a*d*d+b*l*d+c*l*l, a*d*d+b*r*d+c*r*r) < 0:
        return False
    return not (c > 0 and 2*c*l < -b*d < 2*c*r and 4*a*c < b*b)

def coeff(M,H,L):
    return (int(M[np.ix_(H,H)].sum()),2*int(M[np.ix_(H,L)].sum()),
            int(M[np.ix_(L,L)].sum()))

def heavy_core(A,H,L):
    # If H induces a complete four-partite graph, each light vertex misses
    # a whole part. Its resulting rational Gram is exact even at x=0.
    B = A[np.ix_(H,H)]
    parts = np.unique(1-B,axis=0)
    if len(parts) != 4 or not np.all(parts.sum(axis=0)==1):
        return None
    col = np.zeros(len(A),dtype=int)
    for j,row in enumerate(parts):
        col[H[row!=0]] = j
    for i in L:
        miss = [j for j in range(4) if not A[i,H[col[H]==j]].any()]
        assert miss
        col[i] = miss[0]
    # Z_ij = [same color]-1/4.
    return coeff(9-(4*A+4*(col[:,None]==col)-1)**2,H,L)

def spectral(A,H,L,x):
    # Unscaled type correction Z=RR'/C², valid for every ratio, not just x.
    C = 512
    v = np.ones(len(A))
    v[L] = np.sqrt(x)
    keep = np.flatnonzero(v)
    u = v[keep]
    ev,V = np.linalg.eigh(A[np.ix_(keep,keep)]*u[:,None]*u)
    R = np.zeros((len(A),len(keep)),dtype=np.int64)
    R[keep] = np.rint(C*V*np.sqrt(np.maximum(-ev,0))/u[:,None]).astype(np.int64)
    B = C*C*A + R@R.T
    assert np.abs(B).max() < 10**7
    return coeff(9*C**4-16*B**2,H,L)

def isolate(A,H,L,s,d):
    w = np.full(len(A),s,dtype=np.int64)
    w[H] = d
    n = int(w.sum())
    P = sp.Matrix((A*w).tolist()).charpoly().as_poly()
    roots = P.intervals(eps=sp.Rational(1,10**12))
    pos = [(a,b,m) for (a,b),m in roots if b>0]
    assert all(a>=0 for a,b,m in pos) and sum(m for _,m in roots)==len(A)
    if 16*sum(m*a*a for a,b,m in pos)>9*n*n:
        print("COUNTEREXAMPLE",hex(mask(A)),w.tolist(),n,pos,flush=True)
        return True
    return False

reps = census(5)+census(6)
assert Counter(map(len,reps))=={9:1,10:144}
packet = b''.join(mask(A).to_bytes(6,'little') for A in reps)
print("class masks (first order 9, rest 10; six bytes little-endian, zlib/base85):",
      base64.b85encode(zlib.compress(packet,9)).decode(),flush=True)
print("chromatic census",Counter((len(A),chrom(A)) for A in reps),flush=True)

for t in (9,10):
    stats = Counter()
    unresolved = []
    for A in (B for B in reps if len(B)==t):
        k = chrom(A)
        # t=light/heavy ranges continuously over [0,1]; every nontrivial
        # two-size direction is represented, including its reversed assignment.
        density = 9*k-16*(k-1)*A
        for bits in range(1,(1<<t)-1):
            H = np.array([i for i in range(t) if bits>>i & 1])
            L = np.array([i for i in range(t) if not bits>>i & 1])
            q = coeff(density,H,L)
            stats["directions"] += 1
            if covers(q,0,1,1):
                stats["density only"] += 1
                continue
            pool = [q]
            z = heavy_core(A,H,L)
            if z is not None:
                pool.append(z)
            if any(covers(f,0,1,1) for f in pool):
                stats["core only after density"] += 1
                continue
            def check(l,r,d,depth):
                if any(covers(f,l,r,d) for f in pool):
                    stats["certified leaves"] += 1
                    return True
                for x in ([(l+r)/(2*d),0.] if l==0 else [(l+r)/(2*d)]):
                    f = spectral(A,H,L,x)
                    pool.append(f)
                    stats["rational spectral Grams"] += 1
                    if covers(f,l,r,d):
                        stats["certified leaves"] += 1
                        return True
                if depth == 15:
                    if len(unresolved) < 5:
                        assert not isolate(A,H,L,l+r,2*d)
                    unresolved.append((hex(mask(A)),hex(bits),l,r,d))
                    return False
                stats["max subdivision depth"] = max(stats["max subdivision depth"],depth+1)
                return check(2*l,l+r,2*d,depth+1) and check(l+r,2*r,2*d,depth+1)
            if check(0,1,1,0):
                stats["remaining directions certified"] += 1
    print("order",t,dict(stats),"unresolved directions",len(unresolved),
          unresolved[:5],flush=True)
```
