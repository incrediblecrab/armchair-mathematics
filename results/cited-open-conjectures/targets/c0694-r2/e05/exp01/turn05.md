```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import factorial
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

@lru_cache(None)
def parts(n, m=16):
    if n == 0:
        return ((),)
    return tuple((a,)+q for a in range(min(n,m),0,-1) for q in parts(n-a,a))

@lru_cache(None)
def chi(lam, mu):
    if not mu:
        return int(not lam)
    B = {(lam[i] if i<len(lam) else 0)+15-i for i in range(16)}
    s = 0
    for b in B:
        a = b-mu[0]
        if a<0 or a in B:
            continue
        nb = sorted((B-{b})|{a}, reverse=True)
        nu = tuple(x for i,v in enumerate(nb) if (x:=v-15+i)>0)
        s += (-1)**sum(a<v<b for v in B)*chi(nu,mu[1:])
    return s

I = bytes(range(16))
def perm(cycles):
    p = bytearray(I)
    for cyc in cycles:
        for i,j in zip(cyc,cyc[1:]+cyc[:1]):
            p[i]=j
    return bytes(p)
def table(g):
    return g+bytes(range(16,256))
def inv(g):
    return bytes(g.index(i) for i in I)
def typ(p):
    mask = 65535
    ls = []
    while mask:
        j = (mask & -mask).bit_length()-1
        n = 0
        while mask & (1<<j):
            mask ^= 1<<j
            j = p[j]
            n += 1
        ls.append(n)
    return tuple(sorted(ls,reverse=True))

P = parts(16)
zero = [q for q in P if sum(a*(a-1)//2-i*a for i,a in enumerate(q))==0]
# k(gh^-1)/16! is the orthogonal spectral projector onto ker(T).
kernel = {p:sum(chi(q,(1,)*16)*chi(q,p) for q in zero) for p in P}
assert not any(kernel[p] for p in P if len(p)%2)
T = [perm([x]) for x in combinations(I,2)]
forb = {t.translate(table(u)) for i,t in enumerate(T) for u in T[:i]}
assert len(forb)==6580

def modpiv(A,p=1000003):
    R = np.array(A,dtype=np.int64)%p
    h = 0
    piv = []
    for j in range(R.shape[1]):
        nz = np.flatnonzero(R[h:,j])
        if not len(nz): continue
        v = h+int(nz[0])
        R[[h,v]]=R[[v,h]]
        row = R[h]*pow(int(R[h,j]),-1,p)%p
        R[h+1:] = (R[h+1:]-R[h+1:,j:j+1]*row)%p
        piv.append(j)
        h+=1
        if h==len(R): break
    return piv

for cycles in [((0,1,2,3,4),),((0,1,2,3),(4,5))]:
    k = sum(map(len,cycles))
    c = perm(cycles)
    rotations = []
    for shifts in product(*(range(len(q)) for q in cycles)):
        r = list(range(k))
        for q,a in zip(cycles,shifts):
            for i,j in enumerate(q): r[j]=q[(i+a)%len(q)]
        rotations.append(tuple(r))
    def key(g):
        gap=[]; nex=[]; seen=(1<<k)-1
        for i in range(k):
            j=g[i]; a=0
            while j>=k:
                seen |= 1<<j
                j=g[j]; a+=1
            gap.append(a); nex.append(j)
        rest=[]
        for i in range(k,16):
            if seen & (1<<i): continue
            j=i; a=0
            while not seen & (1<<j):
                seen|=1<<j; j=g[j]; a+=1
            rest.append(a)
        return min(tuple(sorted((r[i],r[nex[i]],gap[i]) for i in range(k)))
                   for r in rotations), tuple(sorted(rest))
    S = {I,c} | forb | {g.translate(table(c)) for g in forb}
    groups = defaultdict(list)
    for g in sorted(S):
        groups[key(g)].append(g)
    groups = list(groups.values())
    reps = [F[0] for F in groups]
    tab = [[table(inv(h)) for h in F] for F in groups]
    def row(g):
        return [sum(kernel[typ(g.translate(h))] for h in F) for F in tab]
    G = [row(g) for g in reps]
    # Solve for 120*f(g)=1+sum_J a[J]*sum_{h in J} k(gh^-1).
    # All odd equations hold identically; check EVERY prescribed coordinate exactly.
    b = [119 if g in (I,c) else -1 for g in reps]
    piv = modpiv(G)
    def dm(M):
        return DomainMatrix.from_list(M,ZZ)
    A = dm([[G[i][j] for j in piv] for i in piv])
    rhs = dm([[b[i]] for i in piv])
    y,den = A.solve_den(rhs, method="rref")
    yn = [int(u[0]) for u in y.to_list()]
    den = int(den)
    if den<0: den=-den; yn=[-u for u in yn]
    err = [sum(v*r[j] for j,v in zip(piv,yn))-den*t for r,t in zip(G,b)]
    print("branch", tuple(map(len,cycles)), "specified orbits",len(G),
          "independent projector columns mod 1000003",len(piv),
          "exact nonzero pin/zero residuals",sum(v!=0 for v in err),
          "common denominator bits",den.bit_length(),flush=True)
    if any(err):
        print("exact ranks",dm(G).rank(),dm([r+[t] for r,t in zip(G,b)]).rank(),flush=True)
        continue
    # Probe the bounds of this particular rational solution, not of all solutions.
    probes = {perm([q]) for q in [(0,2,1,4,3),(1,3,5,7,9),(6,7,8,9,10),
                                   (0,1,2,3,4,5,6),(8,9,10,11,12,13,14)]}
    probes |= {g.translate(table(c)) for g in list(probes)}
    probes -= S
    from fractions import Fraction
    vs = [Fraction(den+sum(v*r[j] for j,v in zip(piv,yn)),120*den)
          for g in sorted(probes) for r in [row(g)]]
    print("probe count",len(vs),"negative",sum(v<0 for v in vs),
          "above one",sum(v>1 for v in vs),
          "min/max (display decimals only)",float(min(vs)),float(max(vs)),flush=True)
```
