```python
from math import prod
from functools import cache
from itertools import product

@cache
def flag_rows(r):
    L = r-1
    full = (1 << L)-1
    stable = [s for s in range(1 << (L-1)) if not (s & (s << 1))]
    rows = []
    for T in range(full+1):
        ranks = tuple(j for j in range(1,r) if T & (1 << (j-1)))
        w = [0]*(L//2+1)
        for s in stable:
            if not (s & T):
                w[s.bit_count()] += (-1)**((full ^ s ^ T).bit_count())
        rows.append((ranks, tuple(w)))
    return rows

def signals(q,g):
    # Positive entries certify alternating signs, from z=0 towards -infinity.
    def at(a,b):
        return sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))
    if len(g)==3:
        return (g[0], -at(-2*q,5), g[-1])
    return (g[0], -at(-q*q,3*(q+1)), at(-q,1), g[-1])

@cache
def smallG(q,n,d):
    if not 0<=d<=n: return 0
    return prod(q**(n-i)-1 for i in range(d))//prod(q**(i+1)-1 for i in range(d))

def pencil(q,r,m):
    L=r-1
    g=[0]*(L//2+1)
    for ranks,w in flag_rows(r):
        f=1
        if ranks:
            j=ranks[0]
            f=(smallG(q,r,j)-smallG(q,r-2,j)
               -(q+1-m)*(smallG(q,r-1,j)-smallG(q,r-2,j)))
            f*=prod(smallG(q,r-a,b-a) for a,b in zip(ranks,ranks[1:]))
        for i,v in enumerate(w): g[i]+=v*f
    return g

def tri(j): return j*(j-1)//2

@cache
def deleted_weights(q,r):
    L=r-1
    D=[prod(q**i-1 for i in range(1,h+1)) for h in range(L+1)]
    W={}
    for ranks,w in flag_rows(r):
        if not ranks:
            empty=tuple(v*q**tri(L)*D[L] for v in w)
            continue
        j,t=ranks[0],ranks[-1]
        gaps=[b-a for a,b in zip((0,)+ranks,ranks)]
        # Common positive denominator q^binom(L,2) prod_{i=1}^L (q^i-1).
        scale=q**(tri(L)-tri(t))*(D[L]//prod(D[d] for d in gaps))
        row=W.setdefault((j,t),[0]*len(w))
        for i,v in enumerate(w): row[i]+=scale*v
    return empty,W

def deleted_scaled(q,r,X,K):
    empty,W=deleted_weights(q,r)
    g=list(empty)
    x=[X-q**i for i in range(r-1)]
    k=[K-q**i for i in range(r-1)]
    prefix=[prod(x[:j])-prod(k[:j]) for j in range(r)]
    for (j,t),w in W.items():
        f=prefix[j]*prod(x[j:t])
        for i,v in enumerate(w): g[i]+=v*f
    return g

def newton_certificate(shape,values):
    # In each axis replace P(0),...,P(d) by Delta^i P(0), i=0,...,d.
    # These are coefficients in the binomial basis, nonnegative on N.
    for a,h in enumerate(shape):
        others=[range(v) if i!=a else range(1) for i,v in enumerate(shape)]
        for p in product(*others):
            keys=[p[:a]+(i,)+p[a+1:] for i in range(h)]
            row=[values[k] for k in keys]
            for k in keys:
                values[k]=row[0]
                row=[tuple(y-x for x,y in zip(b,c)) for b,c in zip(row,row[1:])]
    origin=values[(0,)*len(shape)]
    assert min(origin)>0,origin
    nz=[0]*len(origin)
    neg=[0]*len(origin)
    first=[None]*len(origin)
    for k,row in values.items():
        for i,v in enumerate(row):
            nz[i]+=v!=0
            neg[i]+=v<0
            if v<0 and first[i] is None: first[i]=k
    return tuple(nz),tuple(neg),tuple(first)

for r in (6,7):
    L=r-1
    d=L//2
    for mname in ('2','q+1'):
        # A complete flag has Gaussian degree binom(r,2), bounding all subflags.
        h=tri(r)+2*d+1
        values={(i,):signals(i+2,pencil(i+2,r,2 if mname=='2' else i+3))
                for i in range(h)}
        print("pencil",r,mname,newton_certificate((h,),values),flush=True)
    for ktype in list(range(L))+['large']:
        # k<L: X=q^r (1+v), K=q^k.
        # k>=L: K=q^L (1+u), X=q^r (1+u)(1+v).
        # In both charts X=q^n and K=q^k at every desired parameter.
        # Conservative degrees: q <= L^2 + r*L + 2*d; u,v <= L.
        h=L*L+r*L+2*d+1
        shape=(h,L+1 if ktype=='large' else 1,L+1)
        values={}
        for i,u,v in product(*(range(vv) for vv in shape)):
            q=i+2
            K=q**L*(1+u) if ktype=='large' else q**ktype
            X=q**r*(1+v)*(1+u)
            values[i,u,v]=signals(q,deleted_scaled(q,r,X,K))
        print("flat",r,ktype,newton_certificate(shape,values),flush=True)
```
