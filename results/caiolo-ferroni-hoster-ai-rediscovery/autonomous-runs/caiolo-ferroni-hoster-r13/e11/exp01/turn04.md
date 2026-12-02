```python
from collections import Counter
from math import comb

def geometry(q,N):
    eta = (-1)**((q-1)//2)
    L = [(q**j-1)//(q-1) for j in range(N+1)]
    points,C,D = {},{},{}
    for n in range(N+1):
        for b in range(n+1):
            k = n-b
            for e in ((1,-1) if k else (1,)):
                T = n,b,e
                if not k:
                    i = p = m = 0
                elif k%2:
                    a = e*eta**(k//2)*q**(k//2)
                    i,p,m = L[k-1],(q**(k-1)+a)//2,(q**(k-1)-a)//2
                else:
                    a = e*eta**(k//2)*q**(k//2-1)
                    i,p,m = L[k-1]+a,(q**(k-1)-a)//2,(q**(k-1)-a)//2
                points[T] = L[b]+q**b*i,q**b*p,q**b*m
                C[T] = {U:c for U,c in [((n-1,b-1,e),L[b]*q**k),
                                      ((n-1,b+1,e*eta),i),
                                      ((n-1,b,e),p),((n-1,b,-e),m)] if c}
                row = Counter()
                for U,c in C[T].items():
                    for V,v in D[U].items():
                        row[V] += c*v
                for V,v in row.items():
                    row[V],rem = divmod(v,L[n-V[0]])
                    assert not rem
                row[T] = 1
                D[T] = dict(row)
    return points,C,D

def augment(D,C,cnt,N):
    F = {}
    for T,row in D.items():
        n = T[0]
        if n==0:
            F[T] = [1]
            continue
        if n>=N or any(cnt[U]==cnt[T] for U in C[T]):
            continue
        S = [[0]*(j//2+1) for j in range(n)]
        for U,c in row.items():
            j = U[0]
            if j<n and U in F:
                for h,v in enumerate(F[U]):
                    S[j][h] += c*v
        p,g = [],[]
        for h in S:
            for i,v in enumerate(g):
                h[i] -= v
            for i,v in enumerate(p):
                h[i+1] -= v
            p,g = g,h
        f = g+[0]*(1+n//2-len(g))
        for i,v in enumerate(p):
            f[i+1] += v
        F[T] = f
    return F

grid = [((16+j)<<max(0,k),16<<max(0,-k)) for k in range(-18,17) for j in range(16)]

def ev(g,t):
    a,b = t
    v,den = g[-1],1
    for c in reversed(g[:-1]):
        den *= b
        v = den*c-a*v
    return v

def certify(W,cache,r):
    d = (r-1)//2
    if not(W[0][0]>0 and W[0][-1]>0 and all(g[0]>=0 and g[-1]>=0 for g in W)):
        return False
    def good(t,i):
        sg = (-1)**i
        return sg*ev(W[0],t)>0 and all(sg*ev(g,t)>=0 for g in W[1:])
    if r in cache and all(good(t,i) for i,t in enumerate(cache[r],1)):
        return True
    cuts = []
    pos = 0
    for i in range(1,d):
        while pos<len(grid) and not good(grid[pos],i):
            pos += 1
        left = pos
        while pos<len(grid) and good(grid[pos],i):
            pos += 1
        if pos==left:
            return False
        cuts.append(grid[(left+pos-1)//2])
    cache[r] = cuts
    return True

def sweep(q,N=24):
    points,C,D = geometry(q,N)
    B = [[0]*(N+1) for _ in range(N+1)]
    epi = [[0]*(N+1) for _ in range(N+1)]
    for n in range(N+1):
        B[n][0] = epi[n][0] = 1
        for i in range(1,n+1):
            B[n][i] = B[n-1][i-1]+q**i*B[n-1][i]
            epi[n][i] = epi[n][i-1]*(q**n-q**(i-1))
    for mask in (2,1,3,6,7):
        cnt = {T:sum(v for j,v in enumerate(p) if mask>>j&1) for T,p in points.items()}
        F = augment(D,C,cnt,N)
        cuts,stats,fail = {},Counter(),[]
        for T,row in D.items():
            n,b,e = T
            if n!=N or any(cnt[U]==cnt[T] for U in C[T]):
                continue
            # Add m radical coordinates. S[j][s] is the coefficient of
            # [m choose s]_q in the sum of F-gammas over j-dimensional flats.
            S = [[[0]*(j//2+1) for s in range(j+1)] for j in range(N)]
            for V,v in row.items():
                u,bv,evv = V
                for j in range(u,N):
                    i = j-u
                    U = j,bv+i,evv
                    if U not in F:
                        continue
                    for s in range(i,j+1):
                        a = v*B[s][i]*epi[u][s-i]
                        dest = S[j][s]
                        for h,c in enumerate(F[U]):
                            dest[h] += a*c
            prev,cur = [],[]
            for r,Ws in enumerate(S,1):
                for s,g in enumerate(cur):
                    for h,c in enumerate(g):
                        Ws[s][h] -= c
                for s,g in enumerate(prev):
                    for h,c in enumerate(g):
                        Ws[s][h+1] -= c
                prev,cur = cur,Ws
                if r<5:
                    continue
                W = [g for g in cur if any(g)]
                assert W[0] is cur[0]
                if not certify(W,cuts,r):
                    fail.append((T,r))
                    continue
                stats['families'] += 1
                stats['weights'] += len(W)
                if q==3 and mask==2 and T==(24,19,1) and r==5:
                    print("ARBITRARY RADICAL CHECK",T,r,"W0",W[0],
                          "W4",Ws[4],"cut",cuts[r],flush=True)
        print("q,mask",q,mask,"certified",dict(stats),"uncertified",len(fail),
              "first",fail[:4],flush=True)

for q in (3,5,7):
    sweep(q)
```
