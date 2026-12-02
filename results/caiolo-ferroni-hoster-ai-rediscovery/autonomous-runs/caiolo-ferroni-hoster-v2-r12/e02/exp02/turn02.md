```python
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations
from math import comb, prod
import sympy as sp

pts = range(1,16)
def bit(i): return 1 << (i-1)
lines = {bit(i)|bit(j)|bit(i^j) for i,j in combinations(pts,2)}
planes = [sum(bit(i) for i in pts if (i&h).bit_count()%2 == 0) for h in pts]
basis = (1,2,4,8)
extras = [i for i in pts if i not in basis]
groups = defaultdict(list)
for mask in range(2048):
    B = sum(map(bit,basis)) | sum(bit(p) for j,p in enumerate(extras) if mask>>j&1)
    L = [(l,(l&B).bit_count()) for l in lines if (l&B).bit_count() >= 2]
    A = [h for h in planes if not any((h&B)&~l == 0 for l in lines)]
    incid = [n for h in A for l,n in L if not l&~h]
    f = (1,B.bit_count(),len(L),sum(n for l,n in L),len(A),
         sum((h&B).bit_count() for h in A),len(incid),sum(incid))
    groups[f].append(mask)
assert len(groups)==36

def gauss(n,q):
    G = [[1]]
    for a in range(1,n+1):
        p = G[-1]
        G.append([1]+[p[b-1]+q**b*p[b] for b in range(1,a)]+[1])
    return G

def gamma_weights(s,q):
    # Independent route: count flags of each lifted rank set, then apply Thm 4.9.
    r = s+4
    G = gauss(s,q)
    @cache
    def flags(a,w,T):
        if not T:
            return (1,0,0,0,0,0,0,0)
        k = T.bit_length()
        rest = T ^ (1<<(k-1))
        v = [0]*8
        for j in range(1,w+1):
            b = k-j
            if not 0<=b<=a:
                continue
            z = G[a][b]*q**((a-b)*j)
            flag = (1<<(j-1)) if j<w else 0
            for h,c in enumerate(flags(b,j,rest)):
                if c:
                    v[h|flag] += z*c
        return tuple(v)
    N = 1<<(r-1)
    h = [list(flags(s,4,T)) for T in range(N)]
    flags.cache_clear()
    for j in range(r-1):
        v = 1<<j
        for T in range(N):
            if T&v:
                h[T] = [a-b for a,b in zip(h[T],h[T^v])]
    W = [[0]*8 for _ in range((r-1)//2+1)]
    for S in range(N//2):
        if S&(S<<1)==0:
            row = W[S.bit_count()]
            for i,c in enumerate(h[N-1-S]):
                row[i] += c
    return W

def unpack(n,base,D):
    # Unique signed digits when the coefficient norm is < base/2.
    v = []
    for _ in range(D+1):
        c = n & (base-1)
        if c>=base//2: c -= base
        v.append(c)
        n = (n-c)//base
    assert n==0
    while len(v)>1 and v[-1]==0: v.pop()
    return v

def ev(p,t):
    v=0
    for a in reversed(p): v=v*t+a
    return v

def shift(p,t):
    p=list(p)
    for k in range(len(p)-2,-1,-1):
        for j in range(k,len(p)-1):
            p[j] += t*p[j+1]
    return p

def disc_template(d):
    y=sp.Symbol("y")
    a=sp.symbols("a:"+str(d+1))
    D=sp.Poly(sp.discriminant(sum(c*y**(d-i) for i,c in enumerate(a)),y),*a)
    return [(exps,int(coeff)) for exps,coeff in D.terms()]

def disc_poly(P,terms):
    norms=[sum(map(abs,p)) for p in P]
    bound=sum(abs(c)*prod(a**k for a,k in zip(norms,e)) for e,c in terms)
    base=1<<(bound.bit_length()+1)
    d=len(P)-1
    powers=[[ev(p,base)**k for k in range(2*d-1)] for p in P]
    value=sum(c*prod(p[k] for p,k in zip(powers,e)) for e,c in terms)
    return unpack(value,base,(2*d-2)*max(len(p)-1 for p in P))

for s in (5,7):
    d=(s+3)//2
    D=4*s+comb(s,2)
    # At q=1 each flag step has <=66*2^s choices; each Gaussian weight
    # has nonnegative coefficients. Boolean inversion and stable-set summation
    # together cost at most 2^(2r-3) in coefficient norm.
    base=1<<192
    assert (66*2**s)**(s+3)*2**(2*(s+4)-3)<base//2
    packed=gamma_weights(s,base)
    W=[[unpack(v,base,D) for v in row] for row in packed]
    shape=lambda p,i: p[i] if i<len(p) else 0
    forms=[[shape(p,D) for p in W[k]] for k in range(3)]
    print("s",s,"outer quadratic coefficient forms on flags:",forms,flush=True)
    terms=disc_template(d)
    tails=Counter()
    ncoeffs=Counter()
    minima={}
    worst_disc=None
    for f,masks in groups.items():
        P=[unpack(sum(a*b for a,b in zip(row,f)),base,D) for row in packed]
        disc=disc_poly(P,terms)
        q0=2
        while True:
            tests=[shift(p,q0) for p in (P[0],P[-1],disc)]
            if all(min(p)>0 for p in tests): break
            q0*=2
            assert q0<=2**20
        tails[q0]+=len(masks)
        ncoeffs[q0,tuple(len(p)-1 for p in tests)]+=1
        for name,p in zip(("leading","constant","discriminant"),tests):
            record=(min(p),masks[0],p.index(min(p)),q0)
            minima[name]=min(record,minima.get(name,record))
        # Verify all finite gaps, and one root count at the start of the tail.
        y=sp.Symbol("y")
        q=2
        while q<=q0:
            g=[ev(p,q) for p in P]
            poly=sp.Poly.from_list(g,y,domain=sp.ZZ)
            assert int(poly.discriminant())==ev(disc,q)
            assert g[0]>0 and g[-1]>0 and poly.count_roots(-sp.oo,0)==d
            q*=2
        if 2047 in masks:
            print("full binary Q, independent flag route:",[ev(p,2) for p in P],flush=True)
    print("tail starts (mask counts)",dict(tails),
          "degrees (flag-vector counts)",dict(ncoeffs),
          "shifted coefficient minima (value, mask, exponent, shift)",minima,flush=True)
```
