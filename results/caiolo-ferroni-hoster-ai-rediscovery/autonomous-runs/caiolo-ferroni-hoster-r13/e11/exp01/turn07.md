```python
from collections import Counter
from functools import cache
from math import gcd

def experiment(q):
    Rmax = 23
    eta = (-1)**((q-1)//2)
    L = [(q**j-1)//(q-1) for j in range(53)]

    @cache
    def lines(k,e):
        if not k:
            return 0,0,0
        if k%2:
            a = e*eta**(k//2)*q**(k//2)
            return L[k-1], (q**(k-1)+a)//2, (q**(k-1)-a)//2
        a = e*eta**(k//2)*q**(k//2-1)
        return L[k-1]+a, (q**(k-1)-a)//2, (q**(k-1)-a)//2

    points,C,D = {},{},{}
    for n in range(Rmax+1):
        for b in range(n+1):
            k = n-b
            for e in ((1,-1) if k else (1,)):
                T = n,b,e
                i,p,m = lines(k,e)
                points[T] = L[b]+q**b*i, q**b*p, q**b*m
                C[T] = {U:c for U,c in [((n-1,b-1,e),L[b]*q**k),
                        ((n-1,b+1,e*eta),i),((n-1,b,e),p),((n-1,b,-e),m)] if c}
                row = Counter()
                for U,c in C[T].items():
                    for V,v in D[U].items():
                        row[V] += c*v
                for V,v in row.items():
                    row[V],rem = divmod(v,L[n-V[0]])
                    assert not rem
                row[T] = 1
                D[T] = dict(row)

    @cache
    def gaussian(n,j):
        if j<0 or j>n:
            return 0
        if j==0:
            return 1
        return gaussian(n-1,j-1)+q**j*gaussian(n-1,j)

    @cache
    def orthframes(n,e,j,f):
        # Ordered orthogonal lines, with norms +,...,+,f.
        if not j:
            return int(f==1)
        v = 1
        for h in range(j-1):
            v *= lines(n-h,e)[1]
        return v*lines(n-j+1,e)[1 if f==1 else 2]

    def base_row(k,e):
        # For a subspace with radical H, first count totally isotropic H,
        # then nondegenerate subspaces in H^perp/H.
        row = Counter()
        isotropic = 1
        for b in range(min(Rmax,k//2)+1):
            n,det = k-2*b,e*eta**b
            for j in range(min(n,Rmax-b)+1):
                for f in ((1,-1) if j else (1,)):
                    v,rem = divmod(orthframes(n,det,j,f),orthframes(j,f,j,f))
                    assert not rem
                    if v:
                        row[j+b,b,f] = isotropic*v
            isotropic,rem = divmod(isotropic*lines(n,det)[0],L[b+1])
            assert not rem
            if not isotropic:
                break
        for j in range(min(Rmax,k)+1):
            assert sum(v for T,v in row.items() if T[0]==j)==gaussian(k,j)
        return row

    for k in (3,12,23):
        for e in (1,-1):
            assert base_row(k,e)==D[k,0,e]

    def aug(mask):
        cnt = {T:sum(v for j,v in enumerate(p) if mask>>j&1) for T,p in points.items()}
        F = {}
        for T,row in D.items():
            n = T[0]
            if not n:
                F[T] = (1,)
                continue
            if any(cnt[U]==cnt[T] for U in C[T]):
                continue
            S = [[0]*(j//2+1) for j in range(n)]
            for U,c in row.items():
                if U in F:
                    for h,v in enumerate(F[U]):
                        S[U[0]][h] += c*v
            p,g = [],[]
            for s in S:
                for i,v in enumerate(g):
                    s[i] -= v
                for i,v in enumerate(p):
                    s[i+1] -= v
                p,g = g,s
            a = g+[0]*(1+n//2-len(g))
            for i,v in enumerate(p):
                a[i+1] += v
            F[T] = tuple(a)
        return F

    @cache
    def graph_factors(u,i):
        # Given intersection dimension i with the added radical, group
        # graphs by the dimension s of their projection onto that radical.
        out = []
        epi = 1
        for t in range(u+1):
            out.append((i+t,gaussian(i+t,i)*epi))
            epi *= q**u-q**t
        return out

    def weights(row,F):
        p,g = [],[]
        for j in range(Rmax+1):
            by_u = [[0]*(j//2+1) for _ in range(j+1)]
            for (u,h,e),v in row.items():
                if u<=j:
                    f = F.get((j,h+j-u,e))
                    if f:
                        dest = by_u[u]
                        for l,c in enumerate(f):
                            dest[l] += v*c
            S = [[0]*(j//2+1) for _ in range(j+1)]
            for u,tot in enumerate(by_u):
                for s,c in graph_factors(u,j-u):
                    for l,v in enumerate(tot):
                        S[s][l] += c*v
            for s,f in enumerate(g):
                for i,v in enumerate(f):
                    S[s][i] -= v
            for s,f in enumerate(p):
                for i,v in enumerate(f):
                    S[s][i+1] -= v
            p,g = g,S
            if j>=4:
                yield j+1,g

    def value(g,t):
        a,b = t
        v,den = g[-1],1
        for c in reversed(g[:-1]):
            den *= b
            v = c*den-a*v
        return v

    grid = []
    for k in range(-16,18):
        for j in range(32):
            a,b = (32+j)<<max(0,k),32<<max(0,-k)
            v = gcd(a,b)
            grid.append((a//v,b//v))

    def certify(W,stored,r):
        d = (r-1)//2
        if not (W[0][0]>0 and W[0][d]>0 and all(f[0]>=0 and f[d]>=0 for f in W)):
            return False
        def good(t,i):
            s = (-1)**i
            return s*value(W[0],t)>0 and all(s*value(f,t)>=0 for f in W[1:])
        if r in stored and all(good(t,i) for i,t in enumerate(stored[r],1)):
            return True
        pos,cuts = 0,[]
        for i in range(1,d):
            while pos<len(grid) and not good(grid[pos],i):
                pos += 1
            start = pos
            while pos<len(grid) and good(grid[pos],i):
                pos += 1
            if pos==start:
                return False
            cuts.append(grid[(start+pos-1)//2])
        stored[r] = cuts
        return True

    rows = {(k,e):base_row(k,e) for k in range(25,52) for e in (1,-1)}
    for mask in (2,1,3,6,7):
        F = aug(mask)
        stored,fail = {},[]
        families = nonzero = 0
        for (k,e),row in rows.items():
            for r,W in weights(row,F):
                if certify(W,stored,r):
                    families += 1
                    nonzero += sum(any(f) for f in W)
                else:
                    fail.append((k,e,r))
                    continue
                if (q,mask,k,e,r)==(3,2,25,1,5):
                    print("GAP CHECK: arbitrary b, G=sum_s [b choose s]_3 W_s;",
                          "k,e,r",k,e,r,"W0",W[0],"cuts",stored[r],flush=True)
        print("INTERMEDIATE QUOTIENT",q,mask,"arbitrary radical; families",families,
              "nonzero weights",nonzero,"uncertified",len(fail),fail[:8],flush=True)

for q in (3,5,7):
    experiment(q)
```
