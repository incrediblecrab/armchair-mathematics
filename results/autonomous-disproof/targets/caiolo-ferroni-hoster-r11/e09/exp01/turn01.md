```python
from pathlib import Path
import tempfile, json, shutil, importlib.util
from collections import Counter
from itertools import accumulate
from math import comb
import numpy as np

work = Path(tempfile.mkdtemp(prefix="cographic7-", dir=".")).resolve()
print("checkpoint", work, flush=True)
print("optional tools", {p: shutil.which(p) for p in ("geng","nauty-geng","g++","clang++")},
      {p: bool(importlib.util.find_spec(p)) for p in ("igraph","pynauty","numba")}, flush=True)

common = r'''
from math import comb
import numpy as np

def cycles(edges):
    piv, basis = {}, []
    for i,(u,v) in enumerate(edges):
        col, mask = (1<<u)^(1<<v), 1<<i
        while col:
            j = col.bit_length()-1
            if j not in piv:
                piv[j] = col,mask
                break
            c,b = piv[j]
            col ^= c
            mask ^= b
        if not col:
            basis.append(mask)
    return basis

def canon(n, edges):
    A = [[0]*n for _ in range(n)]
    for u,v in edges:
        A[u][v] += 1
        if u != v:
            A[v][u] += 1
    def search(P):
        while True:
            Q = []
            for C in P:
                if len(C)==1:
                    Q.append(C)
                    continue
                groups = {}
                for u in C:
                    sig = (A[u][u],) + tuple(sum(A[u][v] for v in D) for D in P)
                    groups.setdefault(sig,[]).append(u)
                Q.extend(groups[k] for k in sorted(groups))
            if len(Q)==len(P):
                break
            P = Q
        choices = [(len(C),i) for i,C in enumerate(P) if len(C)>1]
        if not choices:
            order = [C[0] for C in P]
            return bytes(A[u][v] for i,u in enumerate(order) for v in order[i:])
        _,i = min(choices)
        C = P[i]
        reps = []
        best = None
        for u in C:
            if any(A[u][u]==A[v][v] and all(A[u][w]==A[v][w] for w in range(n)
                       if w!=u and w!=v) for v in reps):
                continue
            reps.append(u)
            val = search(P[:i]+[[u],[v for v in C if v!=u]]+P[i+1:])
            if best is None or val<best:
                best = val
        return best
    return search([list(range(n))])

def zeta(arr):
    N = len(arr)
    a = arr.reshape(N,-1)
    d = 1
    while d<N:
        b = a.reshape(-1,2,d,a.shape[1])
        b[:,1] += b[:,0]
        d *= 2

def nullities(edges):
    N = 1<<len(edges)
    code = [0]
    for b in cycles(edges):
        code.extend([q^b for q in code])
    c = np.zeros(N,dtype=np.int32)
    c[code] = 1
    zeta(c)
    logs = np.full(len(code)+1,-1,dtype=np.int8)
    for i in range(len(code).bit_length()):
        logs[1<<i] = i
    nu = logs[c]
    assert nu.min()>=0
    return nu

def direct_KH(edges):
    m = len(edges)
    nu = nullities(edges)
    N, r = len(nu), int(nu[-1])
    flat = np.ones(N,dtype=bool)
    for j in range(m):
        d = 1<<j
        f = flat.reshape(-1,2,d)
        v = nu.reshape(-1,2,d)
        f[:,1] &= v[:,1]>v[:,0]
    masks, = np.nonzero(flat)
    assert masks[-1]==N-1
    ranks = nu[masks]
    I = [np.flatnonzero(ranks==a) for a in range(r+1)]
    H = np.zeros((len(masks),r+1),dtype=np.int64)
    H[np.arange(len(masks)),ranks] = 1-2*(ranks%2)
    for a in range(r):
        width = max(1,a)
        assert not H[I[a],width:].any()
        s = np.zeros((N,width),dtype=np.int64)
        s[masks[I[a]]] = H[I[a],:width]
        zeta(s)
        for k in range(a+1,r+1):
            t = s[masks[I[k]]] * (-1 if (k-a)%2==0 else 1)
            for j in range(k-a+1):
                H[I[k],j:j+width] += t
    h = list(map(int,H[-1,:r]))
    assert H[-1,r]==0 and h==h[::-1]
    # A cographic spanning set is the complement of a forest.
    mu = sum((-1)**(m-int(b).bit_count()) for b in np.flatnonzero(nu==0))
    assert h[0]==(-1)**r*mu
    g = []
    for j in range((r-1)//2+1):
        g.append(h[j]-sum(g[i]*comb(r-1-2*i,j-i) for i in range(j)))
    return [len(idx) for idx in I], h, g

def disc(g):
    d,c,b,a = map(int,g)
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
'''
(work/"common.py").write_text(common)
exec(common)

# Petersen's theorem: every connected bridgeless cubic multigraph has
# a perfect matching. Its complement consists of cycles, including digons.
def partitions(t,lo=2):
    if not t:
        yield ()
    for k in range(lo,t+1):
        for rest in partitions(t-k,k):
            yield (k,)+rest

def matchings(remaining, mate):
    if not remaining:
        yield tuple(mate)
        return
    u,*rest = remaining
    for i,v in enumerate(rest):
        mate[u],mate[v] = v,u
        yield from matchings(rest[:i]+rest[i+1:],mate)

n = 12
allmatch = set(matchings(list(range(n)),[0]*n))
assert len(allmatch)==10395
parents = {}
factor_orbits = 0
for lens in partitions(n):
    starts = list(accumulate((0,)+lens))[:-1]
    blocks = [list(range(s,s+k)) for s,k in zip(starts,lens)]
    fixed, gens = [], set()
    for i,C in enumerate(blocks):
        fixed.extend(zip(C,C[1:]+C[:1]))
        for target in (C[1:]+C[:1],C[::-1]):
            p = list(range(n))
            for u,v in zip(C,target):
                p[u] = v
            gens.add(tuple(p))
        if i and len(blocks[i-1])==len(C):
            p = list(range(n))
            for u,v in zip(C,blocks[i-1]):
                p[u],p[v] = v,u
            gens.add(tuple(p))
    gens.discard(tuple(range(n)))
    actions = [(p,tuple(p.index(i) for i in range(n))) for p in gens]
    left = allmatch.copy()
    while left:
        M = left.pop()
        stack = [M]
        while stack:
            w = stack.pop()
            for p,inv in actions:
                v = tuple(p[w[j]] for j in inv)
                if v in left:
                    left.remove(v)
                    stack.append(v)
        factor_orbits += 1
        E = sorted(tuple(sorted(e)) for e in fixed+[(i,j) for i,j in enumerate(M) if i<j])
        bas = cycles(E)
        if len(bas)!=7:
            continue
        union = 0
        for b in bas:
            union |= b
        if union!=(1<<18)-1:
            continue
        parents.setdefault(canon(n,E),E)

P = [parents[k] for k in sorted(parents)]
(work/"parents.json").write_text(json.dumps(P,separators=(",",":")))
print("2-factor/matching orbits",factor_orbits,"bridgeless cubic parents",len(P),
      "by number of doubled edges",sorted(Counter(18-len(set(E)) for E in P).items()),flush=True)
assert direct_KH([(0,1)]*4)[1]==[3,11,3]
for i in sorted({0,len(P)//2,len(P)-1,next(i for i,E in enumerate(P) if len(set(E))==18)}):
    f,h,g = direct_KH(P[i])
    print("parent",i,"edges",P[i],"cyclic sets by nullity",f,"H",h,
          "Gamma",g,"discriminant",disc(g),flush=True)
```
