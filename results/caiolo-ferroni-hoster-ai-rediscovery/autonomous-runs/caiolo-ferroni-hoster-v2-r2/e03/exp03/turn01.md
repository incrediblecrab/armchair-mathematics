```python
from itertools import combinations
from functools import cache
from fractions import Fraction
from collections import Counter
from math import comb, gcd
import numpy as np
import sympy as sp

T = (123,124,135,146,156,236,245,256,345,346)
edges = list(combinations(range(1,7),2))
columns = {}
for i,j,k in combinations(range(1,7),3):
    v = [0]*15
    for e,a in [((i,j),1), ((i,k),-1), ((j,k),1)]:
        v[edges.index(e)] = a
    columns[100*i+10*j+k] = tuple(v)
missing = sorted(columns.keys()-set(T))
choices = [s for k in range(4) for s in combinations(missing,k)]
contractions = [(123,124),(123,345)]

def rank_tables(field,C):
    col = {t: tuple(a % 2 for a in v) if field=="F2" else v
           for t,v in columns.items()}
    def extend(b,t):
        v = col[t]
        for j,w in b:
            if v[j]:
                if field=="F2":
                    v = tuple(a^c for a,c in zip(v,w))
                else:
                    p,q = w[j],v[j]
                    v = tuple(p*a-q*c for a,c in zip(v,w))
                    h = gcd(*v)
                    if h>1:
                        v = tuple(a//h for a in v)
        for j,a in enumerate(v):
            if a:
                return b+((j,v),)
        return b
    cbase = extend(extend((),C[0]),C[1])
    assert len(cbase)==2
    core = [t for t in T if t not in C]
    table = {}
    for s in choices:
        b = cbase
        for t in s:
            b = extend(b,t)
        bases = [b]
        for t in core:
            bases += [extend(b,t) for b in bases]
        table[s] = bytes(len(b)-2 for b in bases)
    for s in choices:
        yield s, b"".join(table[tuple(t for j,t in enumerate(s) if mask>>j&1)]
                          for mask in range(1<<len(s)))

def lattice(raw):
    R = np.frombuffer(raw,dtype=np.uint8)
    n,r = len(raw).bit_length()-1,int(R[-1])
    flat = np.ones(len(R),dtype=bool)
    for j in range(n):
        a = R.reshape(-1,2,1<<j)
        flat.reshape(-1,2,1<<j)[:,0,:] &= a[:,0,:] < a[:,1,:]
    levels = [np.flatnonzero(flat & (R==q)) for q in range(r+1)]
    assert len(levels[0])==len(levels[-1])==1
    return n,r,levels

@cache
def solve(raw):
    n,r,L = lattice(raw)
    H = []
    for q,U in enumerate(L):
        h = np.zeros((len(U),r-q+1),dtype=np.int64)
        h[:,-1] = (-1)**(r-q)   # A[F,top]
        H.append(h)
    guard = 1
    for q in range(r,0,-1):
        U,h = L[q],H[q]
        width = h.shape[1]
        guard += (q+1)*len(U)*int(np.abs(h).max())
        assert guard < 2**62  # bounds all transform sums and partial coefficient updates
        z = np.zeros((len(raw),width),dtype=np.int64)
        z[U] = h
        for j in range(n):
            pair = z.reshape(-1,2,1<<j,width)
            pair[:,0] += pair[:,1]
        for p in range(q):
            k = q-p
            a = z[L[p]] * (-1)**(k+1)
            for shift in range(k+1):
                H[p][:,shift:shift+width] += a
    h = H[0][0].tolist()
    assert h.pop()==0 and h==h[::-1]
    residual = h.copy()
    g = []
    for j in range((r-1)//2+1):
        a = residual[j]
        g.append(a)
        for i in range(r-2*j):
            residual[i+j] -= a*comb(r-1-2*j,i)
    assert not any(residual)
    return r,tuple(g),tuple(h),tuple(map(len,L))

def flag_check(raw):
    n,r,L = lattice(raw)
    chains = {}
    for q in range(1,r+1):
        U = L[q]
        counts = np.ones((len(U),1<<(q-1)),dtype=np.int64)
        for p in range(1,q):
            W = L[p]
            inc = ((U[:,None] & W[None,:])==W).astype(np.int64)
            counts[:,1<<(p-1):1<<p] = inc @ chains[p]
        chains[q] = counts
    beta = chains[r][0].tolist()
    for j in range(r-1):
        bit = 1<<j
        for m in range(len(beta)):
            if m&bit:
                beta[m] -= beta[m^bit]
    g = [0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not (s & (s<<1)):
            g[s.bit_count()] += beta[(len(beta)-1)^s]
    return tuple(g)

t = sp.symbols("t")
@cache
def root_data(g):
    P = sp.Poly.from_list(list(reversed(g)),gens=t)
    D = int(P.discriminant())
    sf = P.sqf_part()
    assert P.eval(0)>0
    return P.degree(),D,int(sf.count_roots(-sp.oo,0)),sf.degree()

records = {}
raws = {}
for field in ("F2","Q"):
    for C in contractions:
        for S,raw in rank_tables(field,C):
            key = field,C,S
            raws[key] = raw
            r,g,h,levels = solve(raw)
            assert r==(7 if field=="F2" and not S else 8)
            d,D,neg,distinct = root_data(g)
            records[key] = (r,g,d,D,neg,distinct,
                            Fraction(D,g[0]**4) if d==3 else None)

print("instances",len(records),"distinct gamma polynomials",len({v[1] for v in records.values()}))
print("(rank,degree,distinct roots,negative roots):",
      sorted(Counter((r,d,distinct,neg) for r,g,d,D,neg,distinct,z in records.values()).items()))
print("degree drops",[(k,v) for k,v in records.items() if v[2]<3][:10])
bad = [k for k,v in records.items() if v[4]!=v[5]]
print("failures",len(bad))
for k in bad[:3]:
    result = flag_check(raws[k])
    assert result==records[k][1]
    print("FAILED",k,records[k],"H and flat counts",solve(raws[k])[2:],"flag gamma",result)

cubics = [k for k,v in records.items() if v[2]==3]
if cubics:
    minimum = min(records[k][-1] for k in cubics)
    ties = [k for k in cubics if records[k][-1]==minimum]
    k = ties[0]
    assert flag_check(raws[k])==records[k][1]
    print("GLOBAL MIN",minimum,"ties",len(ties),"by field and contraction",
          Counter((f,c) for f,c,s in ties))
    print("first minimizer",k,"(rank,g,degree,D,negative,distinct,normalized)",records[k],
          "H and rank-level flat counts",solve(raws[k])[2:],"flag check passed")
    print("first minimizer for each tied field/contraction",
          [next(x for x in ties if x[:2]==fc) for fc in sorted({x[:2] for x in ties})])
    for f in ("F2","Q"):
        for size in range(4):
            group = [k for k in cubics if k[0]==f and len(k[2])==size]
            if group:
                k = min(group,key=lambda k:records[k][-1])
                print("group minimum",f,size,k[1:],records[k][-1],"gamma",records[k][1])
for size in range(4):
    pairs = [(records["F2",c,s],records["Q",c,s])
             for c in contractions for s in choices if len(s)==size]
    print("size",size,"paired gamma differences",sum(a[1]!=b[1] for a,b in pairs),"of",len(pairs))
gs = {v[1] for v in records.values()}
grid = [Fraction(-2)**0 * (-Fraction(2)**j) for j in range(4,-13,-1)]
def ev(g,u):
    return sum(a*u**j for j,a in enumerate(g))
separators = [(a,b) for i,a in enumerate(grid) for b in grid[i+1:]
              if all(ev(g,a)>0 and ev(g,b)<0 for g in gs)]
print("common separators (+,-), first five",separators[:5])
```
