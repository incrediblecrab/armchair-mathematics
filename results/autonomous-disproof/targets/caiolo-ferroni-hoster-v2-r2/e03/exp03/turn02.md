```python
from itertools import combinations
from functools import cache
from collections import Counter
from fractions import Fraction
import numpy as np

T = (123,124,135,146,156,236,245,256,345,346)
Cs = ((123,124),(123,345))
# A cycle is determined by its coordinates off vertex 1, over both fields.
edges = list(combinations(range(2,7),2))
col = {100*i+10*j+k: tuple(int(e==(i,j))-int(e==(i,k))+int(e==(j,k))
                           for e in edges)
       for i,j,k in combinations(range(1,7),3)}
extra = sorted(col.keys()-set(T))
choices = [s for k in range(4) for s in combinations(extra,k)]

def blocks(C,p):
    # Every square minor has absolute value <= (sqrt(3))^10 = 243 < 251,
    # so reduction modulo 251 computes the exact rational ranks.
    def add(b,t):
        if len(b)==10:
            return b
        v = col[t]
        for j,w in b:
            if v[j] % p:
                u = v[j]
                v = tuple((a-u*c)%p for a,c in zip(v,w))
        for j,a in enumerate(v):
            if a % p:
                inv = pow(a,-1,p)
                return b+((j,tuple((inv*c)%p for c in v)),)
        return b

    b = add(add((),C[0]),C[1])
    assert len(b)==2
    bases = [b]
    for t in T:
        if t not in C:
            bases += [add(z,t) for z in bases]
    out = {}
    def visit(s,start,B):
        out[s] = bytes(len(z)-2 for z in B)
        if len(s)<3:
            for i in range(start,len(extra)):
                visit(s+(extra[i],),i+1,[add(z,extra[i]) for z in B])
    visit((),0,bases)
    return out

@cache
def flag_gamma(raw):
    R = np.frombuffer(raw,dtype=np.uint8)
    n,r = len(raw).bit_length()-1,int(R[-1])
    flat = np.ones(len(R),dtype=bool)
    for j in range(n):
        v = R.reshape(-1,2,1<<j)
        flat.reshape(-1,2,1<<j)[:,0] &= v[:,0] < v[:,1]
    # At a fixed rank set each chain is encoded by element entry times.
    assert (r+2)**n * 2**(r+1) < 2**63
    sums = []
    for q in range(1,r+1):
        U = np.flatnonzero(flat & (R==q))
        width = 1<<(q-1)
        z = np.zeros((len(R),width),dtype=np.int64)
        z[U,0] = 1
        for p,w in enumerate(sums,1):
            z[U,1<<(p-1):1<<p] = w[U]
        if q==r:
            beta = z[-1].tolist()
            break
        for j in range(n):
            pair = z.reshape(-1,2,1<<j,width)
            pair[:,1] += pair[:,0]
        sums.append(z)
    for j in range(r-1):
        for m in range(1<<(r-1)):
            if (m>>j)&1:
                beta[m] -= beta[m^(1<<j)]
    g = [0]*4
    for s in range(1<<(r-2)):
        if not (s & (s<<1)):
            g[s.bit_count()] += beta[(len(beta)-1)^s]
    return tuple(g)

def normalized(g):
    a,b,c,d = g
    return Fraction(b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d,a**4)

results = {}
rankdiff, gdiff = Counter(), Counter()
for C in Cs:
    two,rat = blocks(C,2),blocks(C,251)
    for S in choices:
        subs = [tuple(t for j,t in enumerate(S) if mask>>j&1)
                for mask in range(1<<len(S))]
        B,Q = (b"".join(tab[s] for s in subs) for tab in (two,rat))
        diff = tuple((i,y-x) for i,(x,y) in enumerate(zip(B,Q)) if x!=y)
        rankdiff[len(S),diff] += 1
        f,g = flag_gamma(B),flag_gamma(Q)
        gdiff[len(S),tuple(y-x for x,y in zip(f,g))] += 1
        results["F2",C,S] = f
        results["Q",C,S] = g
print("rank disagreements (mask 255 = all eight surviving original faces, no extras):",
      sorted(rankdiff.items()))
print("flag gamma differences Q minus F2 by number added:", sorted(gdiff.items()))
print("flag enumeration:",len(results),"instances;",len(set(results.values())),"distinct G")
for label,keep in (("all",lambda k:True),("rank 8",lambda k:k[0]=="Q" or bool(k[2]))):
    group = [(k,g) for k,g in results.items() if keep(k)]
    z = min(normalized(g) for k,g in group)
    ties = [(k,g) for k,g in group if normalized(g)==z]
    print(label,"min D/G(0)^4",z,"multiplicity",len(ties),"first",ties[0])
def signs(g):
    a,b,c,d = g
    return (d,8*a-4*b+2*c-d,-4096*a+256*b-16*c+d,a)
print("exact component minima of (lc, 8 G(-1/2), -4096 G(-1/16), G(0)):",
      tuple(map(min,zip(*(signs(g) for g in results.values())))))
```
