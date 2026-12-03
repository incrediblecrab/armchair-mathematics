```python
from itertools import product, combinations
from math import gcd
from functools import lru_cache
import numpy as np

def experiment(b):
    n, h = 3*b+1, 2*b+1
    q = n*n
    def pt(x,y): return (x % n)*n + y % n
    neg = [pt(-(z//n), -(z%n)) for z in range(q)]
    def indices(L,k):
        lo = k*(k-1)//2
        return range(lo, lo+k*(L-k)+1)
    def offset(d,e):
        return 3*(d*(b+1)*b//2 + e*b*(b-1)//2)
    def base(d,e):
        a = offset(d,e)
        return tuple(sorted([pt(d*j,1) for j in range(b+1)] +
                            [pt(a+e*j,2) for j in range(b)]))
    def supports(d,e):
        a = offset(d,e)
        W = [set() for _ in range(b+1)]
        for i in range(b+1):
            for j in range(b+1-i):
                y = i+2*j
                for t in indices(b+1,i):
                    for u in indices(b,j):
                        W[i+j].add(pt(d*t+a*j+e*u,y))
        return W
    mats = np.array([m for m in product(range(n),repeat=4)
                     if gcd(m[0]*m[3]-m[1]*m[2],n)==1], dtype=np.int32)
    r,s,u,v = mats.T
    N = len(mats)
    P = np.empty((q,N),dtype=np.uint16)
    for z in range(q):
        x,y = divmod(z,n)
        P[z] = ((r*x+s*y)%n)*n+(u*x+v*y)%n
    params = {}
    for d,e in product(range(n),repeat=2):
        if n//gcd(d,n) >= b+1 and n//gcd(e,n) >= b:
            key = base(d,e)
            assert len(set(key)) == h and sum(z//n for z in key)%n == sum(z%n for z in key)%n == 0
            params.setdefault(key,(d,e))
    left = set(params)
    reps = []
    while left:
        key = min(left,key=params.get)
        ids = np.arange(N)
        for z in key:
            yy = P[z,ids] % n
            ids = ids[(yy==1)|(yy==2)]
        for img in P[np.ix_(key,ids)].T:
            left.discard(tuple(sorted(map(int,img))))
        reps.append(params[key])
    print("n, GL size, distinct raw bases, base orbits:",n,N,len(params),len(reps),flush=True)

    ws = [supports(*de) for de in reps]
    flags = []
    for W in ws:
        f = [0]*q
        for l in range(1,b+1):
            for z in W[l]:
                f[z] |= 1<<l
        flags.append(f)
    orbit = [gcd(z//n,z%n,n) for z in range(q)]
    od = {g:np.array([z for z in range(q) if orbit[z]==g]) for g in set(orbit)}
    def bits(Z): return sum(1<<int(z) for z in set(Z))

    def count(points):
        assert len(points)==len(set(points))==2*n+1
        dp = np.zeros((n+1,n,n),dtype=object)
        dp[0,0,0]=1
        for i,z in enumerate(points):
            k = min(i+1,n)
            dp[1:k+1] += np.roll(dp[:k], divmod(z,n), axis=(1,2))
        return int(dp[n,0,0])

    totals = [0,0,0]
    for ia,W in enumerate(ws):
        # ban[w]'s bit l excludes an image attaining w with l terms.
        # An intersection, a zero b-sum, or a zero (b+1)-sum suffices.
        ban = np.zeros(q,dtype=np.int32)
        for z in W[1]:
            ban[z] |= 1<<1
        for k in range(1,b+1):
            mask = sum(1<<l for l in (b-k,b+1-k) if 1<=l<=b)
            for z in W[k]:
                ban[neg[z]] |= mask
        @lru_cache(None)
        def priority(g,f):
            return np.count_nonzero(ban[od[g]] & f)/len(od[g])
        mates = {}
        for ib,f in enumerate(flags):
            order = sorted((z for z in range(q) if f[z]),
                           key=lambda z:priority(orbit[z],f[z]),reverse=True)
            ids = np.arange(N)
            for z in order:
                ids = ids[(ban[P[z,ids]] & f[z])==0]
                if not len(ids):
                    break
            for mid in ids:
                key = tuple(sorted(int(P[z,mid]) for z in ws[ib][1]))
                mates.setdefault(key,(ib,int(mid)))
        data = []
        for key,(ib,mid) in mates.items():
            pos,minus = [0],[0]
            for k in range(1,b+1):
                Z = [int(P[z,mid]) for z in ws[ib][k]]
                pos.append(bits(Z))
                minus.append(bits(neg[z] for z in Z))
            data.append((key,pos,minus,(reps[ib],mats[mid].tolist())))
        triangles = 0
        for (x,F,_,mx),(y,H,J,my) in combinations(data,2):
            if F[1]&H[1]:
                continue
            if any(F[k]&J[l] for k in range(1,b+1)
                   for l in (b-k,b+1-k) if l>=1):
                continue
            triangles += 1
            points = tuple(W[1])+x+y
            c = count(points)
            if not c:
                print("COUNTEREXAMPLE:",n,reps[ia],mx,my,
                      sorted(divmod(z,n) for z in points),"exact count",c,flush=True)
                return False
        totals[0] += len(mates)
        totals[1] += triangles
        totals[2] += triangles  # each surviving triangle passed the exact DP
        print("first",reps[ia],"compatible distinct mates",len(mates),
              "compatible triangles",triangles,flush=True)
    A = base(1,1)
    specimen = tuple(pt(z//n,t*(z%n)) for t in (1,-1,3) for z in A)
    print("TOTAL n / normalized directed mates / triangles / triangles with witness:",
          n,*totals,"; exact specimen zero-sum count (height multipliers 1,-1,3):",
          count(specimen),flush=True)
    return True

for b in (5,7):
    if not experiment(b):
        break
```
