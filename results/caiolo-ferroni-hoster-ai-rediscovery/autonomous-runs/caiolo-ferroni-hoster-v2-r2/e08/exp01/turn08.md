```python
from itertools import combinations
from collections import Counter
from math import comb, factorial
from time import monotonic
import numpy as np
import sympy as sp

# A placement trade preserving more than the plane sizes: the same
# hyperplane sizes, even the same number of hyperplanes through each plane.
p = (1,1,2,2,3,3,4)
plus = ((0,1,4),(0,2,5),(1,3,6))
minus = ((0,2,3),(0,1,6),(1,4,5))

def flags(B):
    pairs = {e for b in B for e in combinations(b,2)}
    assert len(pairs) == sum(comb(len(b),2) for b in B)
    lines = (*B,*(e for e in combinations(range(len(p)),2) if e not in pairs))
    margins = (Counter((len(b),sum(p[i] for i in b)) for b in lines),
               tuple(sum(i in b for b in lines) for i in range(len(p))))
    joint = Counter((p[i],sum(p[j] for j in b)) for b in lines for i in b)
    return margins,joint

m1,j1 = flags(plus)
m2,j2 = flags(minus)
assert m1 == m2 and j1 != j2
print("common (block cardinality,weight) histogram", sorted(m1[0].items()),
      "incidence degrees",m1[1],flush=True)

X = 1 << 100
assert 2**20 * factorial(20) < X
C = [(-1)**g * ((X**(g+1)-1)//(X-1)) for g in range(21)]
A = [(-X)**g for g in range(21)]

def incidence(a,B,labeled):
    n = a+sum(p)
    r = n-5
    types = (a,*p)
    if labeled:
        caps = (1,)*n
        labels = tuple(i for i,c in enumerate(types) for _ in range(c))
    else:
        caps,labels = types,tuple(range(len(types)))
    shape = tuple(c+1 for c in caps)
    dims = len(shape)
    size = np.zeros(shape,dtype=np.int16)
    support = np.zeros(shape,dtype=np.int16)
    multiplicity = np.ones(shape,dtype=np.int32)
    for i,(c,k) in enumerate(zip(caps,labels)):
        s = (1,)*i+(c+1,)+(1,)*(dims-i-1)
        z = np.arange(c+1,dtype=np.int16).reshape(s)
        size += z
        if k:
            support |= (z<c).astype(np.int16) << (k-1)
        if c>1:
            multiplicity *= np.array([comb(c,j) for j in range(c+1)],dtype=np.int32).reshape(s)
    blocks = [sum(1<<j for j in b) for b in B]
    qr = np.array([min(t.bit_count(),2 if any(t&~b==0 for b in blocks) else 3)
                   for t in range(1<<len(p))],dtype=np.int16)
    ranks = size-5+np.minimum(n-size,2+qr[support])
    hist = np.zeros((n+1,r+1),dtype=np.int64)
    np.add.at(hist,(size.ravel(),ranks.ravel()),multiplicity.ravel())
    flat = np.ones(shape,dtype=bool)
    for i in range(dims):
        ax = (slice(None),)*i
        lo,hi = ax+(slice(None,-1),),ax+(slice(1,None),)
        flat[lo] &= ranks[lo]<ranks[hi]
    nf = int(multiplicity[flat].sum())
    ids = [np.flatnonzero((flat & (ranks==k)).ravel()) for k in range(r)]
    assert len(ids[0])==1
    # val accumulates -sum_{F<G} D(0,F) C(rank(G)-rank(F)).
    val = np.zeros(size.size,dtype=object)
    val[ids[0]] = 1
    h = 0
    for k in range(r):
        Z = np.zeros(shape,dtype=object)
        Z.ravel()[ids[k]] = val[ids[k]]
        for i,c in enumerate(caps):
            ax = (slice(None),)*i
            for b in range(c,0,-1):
                for j in range(b):
                    mult = comb(b,j)
                    if mult==1:
                        Z[ax+(b,)] += Z[ax+(j,)]
                    else:
                        Z[ax+(b,)] += mult*Z[ax+(j,)]
        h += Z[caps]*(A[r-k]-C[r-k])
        zz = Z.ravel()
        for j in range(k+1,r):
            val[ids[j]] -= zz[ids[j]]*C[j-k]
    co = []
    for _ in range(r):
        h,c = divmod(h,X)
        co.append(c)
    assert h==0 and co==co[::-1]
    g = []
    for k in range((r-1)//2+1):
        g.append(co[k]-sum(z*comb(r-1-2*i,k-i) for i,z in enumerate(g)))
    return nf,tuple(g),hist

def sturm(g):
    t = sp.Symbol("t")
    f = sp.Poly.from_list(list(g[::-1]),t,domain=sp.QQ)
    sq = f.exquo(sp.gcd(f,f.diff()))
    chain = sq.sturm()
    def variations(v):
        s = [sp.sign(z) for z in v if z!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (sq.degree(),variations([(-1)**s.degree()*s.LC() for s in chain]),
            variations([s.eval(0) for s in chain]))

start = monotonic()
for a in (2,3,4):
    n = a+sum(p)
    results = [incidence(a,B,False) for B in (plus,minus)]
    assert np.array_equal(results[0][2],results[1][2])
    for name,(nf,g,_),B in zip(("+","-"),results,(plus,minus)):
        print("n",n,"placement",name,"flats",nf,"G",g,"Sturm (d,V(-inf),V(0))",
              sturm(g),flush=True)
        if n==19:
            nf1,g1,h1 = incidence(a,B,True)
            assert (nf1,g1)==(nf,g) and np.array_equal(h1,results[0][2])
            print("  independently inverted on labeled masks",1<<n,
                  "elapsed",round(monotonic()-start,1),flush=True)
    print("G_plus - G_minus",tuple(x-y for x,y in zip(results[0][1],results[1][1])),
          "subset-size/rank histograms identical",flush=True)
```
