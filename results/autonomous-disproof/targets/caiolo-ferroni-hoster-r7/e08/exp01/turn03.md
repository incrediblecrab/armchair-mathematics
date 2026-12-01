```python
from functools import cache
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

t = sp.Symbol("t")

@cache
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def add(d, terms):
    ans = [0] * (1 + d//2)
    for w, p in terms:
        for i, a in enumerate(p):
            ans[i] += w*a
    return tuple(ans)

@cache
def term(p, gap, aug):
    d = gap - 1 + aug
    q = [(-1)**(gap+1+i)*C(d-i, i) for i in range(d//2+1)]
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return tuple(out)

@cache
def boolean(j):
    return (1,) if not j else add(j, ((C(j,i), term(boolean(i),j-i,1)) for i in range(j)))

@cache
def saturated(k,h,s):
    j = k+s
    return add(j, [(C(h,a)*C(s,b),term(boolean(a+b),j-a-b,1))
                   for a in range(k) for b in range(s+1)] +
                  [(C(s,b),term(saturated(k,h,b),s-b,1)) for b in range(s)])

@cache
def uniform(r,n):
    return add(r-1, ((C(n,j),term(boolean(j),r-j,0)) for j in range(r)))

@cache
def delta(r,n,k,h):
    return add(r-1, [
        (C(n-h,s), add(r-1,
            [(1,term(saturated(k,h,s),r-k-s,0))] +
            [(-C(h,j),term(boolean(j+s),r-j-s,0)) for j in range(k,r-s)]))
        for s in range(r-k)])

def H_from_g(r,g):
    d = r-1
    return tuple(sum(a*C(d-2*i,j-i) for i,a in enumerate(g)) for j in range(d+1))

@cache
def sturm(g):
    f = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
    z = 0
    while f.eval(0) == 0:
        f = f.exquo(sp.Poly(t,t))
        z += 1
    p = f.sqf_part()
    chain = p.sturm()
    def variations(s):
        s = [v for v in s if v]
        return sum(a*b < 0 for a,b in zip(s,s[1:]))
    v = tuple(variations([int(sp.sign(q.LC()))*(-1)**q.degree() if pt < 0 else
                          int(sp.sign(q.LC() if pt > 0 else q.eval(0))) for q in chain])
              for pt in (-1,0,1))
    return z, f.degree(), p.degree(), v

def block_masks(n,k,h,l,b,e):
    assert 0 <= e <= k+l-r and h+b-e <= n
    A = (1<<h)-1
    B = ((1<<b)-1) << (h-e)
    return A,B

def residue_counts(r,n,k,A,l,B):
    # r-subsets with sum s mod n, meeting A in < k and B in < l.
    assert C(n,min(r,n//2)) < 2**63
    dp = np.zeros((r+1,k,l,n),dtype=np.int64)
    dp[0,0,0,0] = 1
    for i in range(n):
        a,b = (A>>i)&1,(B>>i)&1
        dp[1:,a:,b:,:] += np.roll(dp[:-1,:k-a,:l-b,:],i,axis=-1)
    return tuple(map(int,dp[r].sum(axis=(0,1))))

def predicted(r,n,k,h,l,b,N):
    return add(r-1,[(1,uniform(r,n)),(1,delta(r,n,k,h)),
                    (1,delta(r,n,l,b)),(-N,uniform(r,r))])

def inversion(r,n,blocks):
    E = (1<<n)-1
    rank = [0]*(1<<n)
    for X in range(1,1<<n):
        sz = X.bit_count()
        if sz<=r and all((X&H).bit_count()<=k for H,k in blocks):
            rank[X] = sz
        else:
            Y = X
            while Y:
                y = Y & -Y
                rank[X] = max(rank[X],rank[X^y])
                Y ^= y
    assert rank[E] == r
    flats = []
    for X in range(1<<n):
        missing = [1<<i for i in range(n) if not X>>i&1]
        for a,b in combinations(missing,2):
            assert rank[X|a]+rank[X|b] >= rank[X]+rank[X|a|b]
        if all(rank[X|a]>rank[X] for a in missing):
            flats.append(X)
    flats.sort(key=lambda X:(rank[X],X))
    ranks = [rank[X] for X in flats]
    mu, H = [], []
    for v,V in enumerate(flats):
        rv = ranks[v]
        lo = [i for i in range(v) if flats[i]&V == flats[i]]
        mv = {v:1}
        hv = [0]*rv if v else [1]
        for u in lo:
            ru = ranks[u]
            bins = [0]*(rv-ru)
            for w in lo:
                val = mu[w].get(u)
                if val is not None:
                    bins[ranks[w]-ru] += val
            mv[u] = -sum(bins)
            # Divide reversed chi by x-1, then apply the rank sign.
            sgn = (-1)**(rv-ru)
            quotient = 0
            for j,c in enumerate(bins):
                quotient -= c
                for i,x in enumerate(H[u]):
                    hv[i+j] += x*quotient*sgn
        mu.append(mv)
        H.append(tuple(hv))
    return len(flats),mu[-1][0],H[-1]

for r,k in ((5,2),(6,3)):
    n,h,l,b = r+6,5,r-1,r+1
    A,B = block_masks(n,k,h,l,b,k+l-r)
    counts = residue_counts(r,n,k,A,l,B)
    s = counts.index(max(counts))
    blocks = [(A,k),(B,l)]
    for I in combinations(range(n),r):
        X = sum(1<<i for i in I)
        if sum(I)%n == s and (A&X).bit_count()<k and (B&X).bit_count()<l:
            blocks.append((X,r-1))
    assert len(blocks)-2 == counts[s]
    assert all((X&Y).bit_count()<=a+b-r for (X,a),(Y,b) in combinations(blocks,2))
    nf,mu,H = inversion(r,n,blocks)
    g = predicted(r,n,k,h,l,b,counts[s])
    assert H == H_from_g(r,g)
    print("definition control",dict(r=r,n=n,k=k,h=h,l=l,b=b,e=k+l-r,
          residue=s,high_r_blocks=counts[s],flats=nf,mobius=mu,H=H,gamma=g,
          discriminant=g[1]**2-4*g[0]*g[2],chow_sturm=sturm(H)),flush=True)

for r in range(5,13):
    shapes = actual = distinct_within_shapes = 0
    largest = None
    for k in range(1,r-1):
        for l in range(max(k+1,r-k),r):
            for e in sorted({0,k+l-r}):
                h,b = k+r+2,l+2
                n = h+b-e+2+r%3
                A,B = block_masks(n,k,h,l,b,e)
                counts = residue_counts(r,n,k,A,l,B)
                shapes += 1
                actual += n
                distinct_within_shapes += len(set(counts))
                for N in set(counts):
                    g = predicted(r,n,k,h,l,b,N)
                    z,d,sq,v = sturm(g)
                    assert z == 0 and d == sq == (r-1)//2 and v == (sq,0,0), (r,n,k,l,e,N,g,v)
                N = max(counts)
                if largest is None or N > largest[0]:
                    largest = (N,(n,k,h,l,b,e,counts.index(N)),predicted(r,n,k,h,l,b,N))
    print("rank",r,"shapes",shapes,"realized residue packings",actual,
          "distinct multiplicities within shapes",distinct_within_shapes,
          "maximum extra blocks",largest[0],"Sturm variations",((r-1)//2,0,0),
          flush=True)
    if r == 12:
        print("rank-12 largest: (count,(n,k,h,l,b,overlap,residue),gamma)",largest)
```
