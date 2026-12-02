```python
import tempfile
from pathlib import Path

src = r'''
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd
from time import monotonic
import numpy as np

parts = (0, 1, 2, 4, 7)
pairs = ((0, 1), (0, 2), (1, 2))
def join(a, b):
    u = a | b
    return 7 if u.bit_count() >= 2 else u
def trank(p):
    return 2 if p == 7 else int(bool(p))
def allows(ok, p):
    return bool(ok & (1 << parts.index(p)))

def block(k):
    V = 3 + k
    edges = [(i,j) for j in range(3,V) for i in range(3)] + list(combinations(range(3,V),2))
    N = 1 << len(edges)
    nu, ids = [], [-1]*N
    sig, info, rows, weight, reps = {}, [], [], [], []
    for m in range(N):
        cc = list(range(V))
        bits = [1 << i for i in range(len(edges)) if m >> i & 1]
        for b in bits:
            i,j = edges[b.bit_length()-1]
            a,z = cc[i],cc[j]
            if a != z:
                cc = [a if v == z else v for v in cc]
        p = sum(1 << i for i,(a,b) in enumerate(pairs) if cc[a] == cc[b])
        u = len(bits)-V+len(set(cc))
        ns = [u+trank(h)+trank(p)-trank(join(p,h)) for h in parts]
        nu.append(ns)
        ok = sum(1 << j for j in range(5) if all(nu[m^b][j] == ns[j]-1 for b in bits))
        if not allows(ok,7):
            continue
        hist = Counter()
        if m:
            d = (m-1)&m
            while True:
                if ids[d] >= 0:
                    hist[ids[d]] += 1
                if not d:
                    break
                d = (d-1)&m
        key = (ns[-1],p,ok,tuple(sorted(hist.items())))
        i = sig.get(key)
        if i is None:
            i = len(info)
            sig[key] = i
            info.append(key[:3])
            rows.append(tuple(hist.items()))
            reps.append([e for j,e in enumerate(edges) if m >> j & 1])
            weight.append(0)
        ids[m] = i
        weight[i] += 1
    return info, rows, weight, reps, ids[-1]

def extras(n):
    cc = [tuple(a.count(j) for j in range(1,5))
          for a in combinations_with_replacement(range(5),n)]
    idx = {c:i for i,c in enumerate(cc)}
    typ = (1,2,4,7)
    def part(c):
        p = 0
        for t,k in zip(typ,c):
            if k:
                p = join(p,t)
        return p
    info, rows, weight, reps = [], [], [], []
    for c in cc:
        leaves = [i for i,k in enumerate(c) for _ in range(k)]
        rest = {}
        for i in set(leaves):
            v = list(c)
            v[i] -= 1
            rest[i] = part(v)
        ok = sum(1 << j for j,h in enumerate(parts)
                 if all((join(h,rest[i]) & typ[i]) == typ[i] for i in rest))
        info.append((sum(c)+c[3],part(c),ok))
        hist = Counter({(0,0,0,0):1})
        for i in leaves:
            out = hist.copy()
            for v,w in hist.items():
                for j in (range(4) if i == 3 else (i,)):
                    y = list(v)
                    y[j] += 1
                    out[tuple(y)] += w
            hist = out
        assert hist.pop(c) == 1
        rows.append(tuple((idx[v],w) for v,w in hist.items()))
        w = factorial(n)//factorial(n-len(leaves))
        for k in c:
            w //= factorial(k)
        weight.append(w)
        reps.append([(t,8+j) for j,i in enumerate(leaves)
                     for t in (range(3) if i == 3 else pairs[i])])
    return info,rows,weight,reps,idx[(0,0,0,n)]

def zeta_axis(a,axis,rows):
    v = np.moveaxis(a,axis,0)
    out = v.copy()
    for i,row in enumerate(rows):
        for j,w in row:
            if w == 1:
                out[i] += v[j]
            else:
                out[i] += w*v[j]
    return np.moveaxis(out,0,axis)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    d = gcd(*a)
    return [v//d for v in a]

def variations(a):
    signs = [v > 0 for v in a if v]
    return sum(i != j for i,j in zip(signs,signs[1:]))

@lru_cache(None)
def sturm(g):
    a = primitive(list(g))
    assert a and a[0] != 0
    d = len(a)-1
    if not d:
        return (0,0)
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a,b]
    while True:
        c = a[:]
        while len(c) >= len(b):
            shift = len(c)-len(b)
            h = gcd(c[-1],b[-1])
            u,v = abs(b[-1])//h, c[-1]//h * (1 if b[-1] > 0 else -1)
            c = [u*x for x in c]
            for i,y in enumerate(b):
                c[shift+i] -= v*y
            c = primitive(c)
        if not c:
            break
        a,b = b,[-x for x in c]
        chain.append(b)
    if len(b) > 1:
        from sympy import Poly, symbols
        sq = Poly.from_list(list(reversed(g)),symbols('t')).sqf_part()
        return sturm(tuple(map(int,reversed(sq.all_coeffs()))))
    return d, variations([p[-1]*(-1)**(len(p)-1) for p in chain])-variations([p[0] for p in chain])

@lru_cache(None)
def core():
    return block(2),block(3)

def solve(n):
    start = monotonic()
    A,B = core()
    E = extras(n)
    blocks = (A,B,E)
    shape = tuple(len(b[0]) for b in blocks)
    rank = np.full(shape,-1,dtype=np.int16)
    for i,(qa,pa,oa) in enumerate(A[0]):
        for j,(qb,pb,ob) in enumerate(B[0]):
            ab = join(pa,pb)
            for k,(qe,pe,oe) in enumerate(E[0]):
                if allows(oa,join(pb,pe)) and allows(ob,join(pa,pe)) and allows(oe,ab):
                    rank[i,j,k] = qa+qb+qe-trank(join(ab,pe))
    R = int(rank.max())
    assert R == 12+2*n and np.count_nonzero(rank == 0) == 1
    m = 19+3*n
    # Theorem 4.9: G(1) is at most the number of maximal chains.
    # A chain's ordered r edge labels determine it, so no digit can carry.
    bits = (factorial(m)//factorial(m-R)).bit_length()+1
    base = 1 << bits
    Q = [1,1]
    for _ in range(2,R+1):
        Q.append(Q[-1]-base*Q[-2])
    ids = [np.flatnonzero(rank.ravel() == r) for r in range(R+1)]
    H = np.zeros(rank.size,dtype=object)
    for r in range(1,R+1):
        H[ids[r]] = (-1)**(r+1)*Q[r-1]
    for s in range(1,R):
        z = np.zeros(shape,dtype=object)
        z.ravel()[ids[s]] = H[ids[s]]
        for axis,b in enumerate(blocks):
            z = zeta_axis(z,axis,b[1])
        z = z.ravel()
        for r in range(s+1,R+1):
            H[ids[r]] -= ((-1)**(r-s)*Q[r-s])*z[ids[r]]
    def unpack(v,r):
        assert 0 < v < base**((r-1)//2+1)
        return tuple((v >> (bits*i)) & (base-1) for i in range((r-1)//2+1))
    w = (np.array(A[2],dtype=np.int64)[:,None,None]*np.array(B[2])[None,:,None]
         *np.array(E[2])[None,None,:]).ravel()
    top = tuple(b[4] for b in blocks)
    print("n",n,"shape",shape,"full_host_gamma_ascending",
          unpack(H[np.ravel_multi_index(top,shape)],R),flush=True)
    stats = []
    for r in range(1,R+1):
        vals,first = np.unique(H[ids[r]],return_index=True)
        repeated = 0
        for v,f in zip(vals,first):
            g = unpack(v,r)
            assert g[0] > 0
            d,neg = sturm(g)
            repeated += d < max(i for i,c in enumerate(g) if c)
            if neg != d:
                i,j,k = np.unravel_index(ids[r][f],shape)
                ed = A[3][i]+[(u+2 if u>=3 else u,v+2 if v>=3 else v) for u,v in B[3][j]]+E[3][k]
                print("DEFICIT TO RECHECK",n,r,g,d,neg,ed,flush=True)
                return False
        stats.append((r,int(w[ids[r]].sum()),len(vals),int(repeated)))
    print("rank,labeled_positive_states,distinct_gamma,repeated_gamma:",stats,
          "seconds",round(monotonic()-start,2),flush=True)
    return True
'''
work = Path(tempfile.mkdtemp(prefix="dual_chow_cographic_"))
module = work / "experiment.py"
module.write_text(src)
print("Reusable module:", module, flush=True)
exec(compile(src, str(module), "exec"))
for n in (0, 1):
    if not solve(n):
        break
```
