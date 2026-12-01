```python
from collections import Counter
from math import gcd

def geometry(q, N):
    L = [(q**j-1)//(q-1) for j in range(N+1)]
    eta = (-1)**((q-1)//2)
    pts, C, D = {}, {}, {}
    for n in range(N+1):
        for b in range(n+1):
            k = n-b
            for e in ((1,-1) if k else (1,)):
                T = n,b,e
                if not k:
                    i = p = m = 0
                elif k % 2:
                    a = e*eta**(k//2)*q**(k//2)
                    i,p,m = L[k-1], (q**(k-1)+a)//2, (q**(k-1)-a)//2
                else:
                    a = e*eta**(k//2)*q**(k//2-1)
                    i,p,m = L[k-1]+a, (q**(k-1)-a)//2, (q**(k-1)-a)//2
                pts[T] = L[b]+q**b*i, q**b*p, q**b*m
                C[T] = {U:c for U,c in [((n-1,b-1,e),L[b]*q**k),
                        ((n-1,b+1,e*eta),i), ((n-1,b,e),p), ((n-1,b,-e),m)] if c}
                row = Counter()
                for U,c in C[T].items():
                    for V,v in D[U].items():
                        row[V] += c*v
                for V,v in row.items():
                    row[V],rem = divmod(v,L[n-V[0]])
                    assert not rem
                row[T] = 1
                D[T] = dict(row)
    return pts,C,D

def augmented(q,mask,pts,C,D):
    cnt = {T:sum(v for j,v in enumerate(p) if mask>>j&1) for T,p in pts.items()}
    F = {}
    for T,row in D.items():
        n = T[0]
        if not n:
            F[T] = (1,)
            continue
        if any(cnt[U]==cnt[T] for U in C[T]):
            continue
        assert n<2 or cnt[T]>=q**(n-2)
        S = [[0]*(j//2+1) for j in range(n)]
        for U,c in row.items():
            if U in F:
                v = S[U[0]]
                for i,h in enumerate(F[U]):
                    v[i] += c*h
        old,cur = [],[]
        for v in S:
            for i,h in enumerate(cur):
                v[i] -= h
            for i,h in enumerate(old):
                v[i+1] -= h
            old,cur = cur,v
        v = cur+[0]*(1+n//2-len(cur))
        for i,h in enumerate(old):
            v[i+1] += h
        F[T] = tuple(v)
    return [set(f for T,f in F.items() if T[0]==j) for j in range(24)]

def scaled_at(f,a,b):
    v,den = f[-1],1
    for c in reversed(f[:-1]):
        den *= b
        v = c*den-a*v
    return v

grid = []
for k in range(-18,17):
    for j in range(12):
        a,b = (12+j)<<max(0,k), 12<<max(0,-k)
        h = gcd(a,b)
        grid.append((a//h,b//h))

def tail(q,mask,pts,C,D):
    F = augmented(q,mask,pts,C,D)
    extrema = []
    for a,b in grid:
        bounds = []
        for fs in F:
            vals = [scaled_at(f,a,b) for f in fs]
            bounds.append((min(vals),max(vals)))
        B = [1,1]
        for h in range(2,24):
            B.append((1 if h%2 else b)*B[-1]+a*B[-2])
        extrema.append((a,b,bounds,B))

    L = [(q**j-1)//(q-1) for j in range(25)]
    A = [q**j*L[j+1] for j in range(24)]
    thresholds, examples = [], {}
    for r in range(5,25):
        R,d = r-1,(r-1)//2
        tests = []
        for a,b,mm,B in extrema:
            lo,hi = mm[R]
            if lo<=0<=hi:
                continue
            sg = 1 if lo>0 else -1
            margin = lo if sg>0 else -hi
            deficit = []
            for j in range(R):
                # G_r(-t) = sum_j (-1)^(R-j) B_(R-j)(t) S_j(-t),
                # B_0=B_1=1, B_h=B_(h-1)+t B_(h-2).
                sig = sg*(-1)**(R-j)
                bad = max(0, -mm[j][0] if sig>0 else mm[j][1])
                homogenize = b if R%2==0 and j%2 else 1
                deficit.append(bad*B[R-j]*homogenize)
            tests.append((sg,margin,deficit,(a,b)))

        def certificate(n):
            # For a spanning norm restriction of dimension n, |E| >= q^(n-2).
            # If N_j counts j-flats, double count adjacent flat incidences:
            # N_j/N_(j+1) <= q^j [j+1]_q / (|E|-[j]_q).
            # These ratio bounds decrease as n increases, with no bound on
            # either the quotient dimension or the radical dimension.
            den = [q**(n-2)-L[j] for j in range(R)]
            assert min(den)>0
            cuts = []
            for sg,margin,deficit,t in tests:
                if sg!=(-1)**(len(cuts)+1):
                    continue
                v = 0
                for j,bad in enumerate(deficit):
                    v = ((v+(bad<<32))*A[j] + den[j]-1)//den[j]
                if v < (margin<<32):
                    cuts.append(t)
                    if len(cuts)==d:
                        return cuts
            return None

        for n in (24,26,28,30,32,36,40,48,64,96):
            cuts = certificate(n)
            if cuts is not None:
                break
        else:
            thresholds.append(None)
            continue
        lo,hi = 23,n
        while hi-lo>1:
            mid = (lo+hi)//2
            if certificate(mid) is None:
                lo = mid
            else:
                hi = mid
        thresholds.append(hi)
        if r in (5,24):
            examples[r] = (hi,certificate(hi))
    print("TAIL q mask",q,mask,"certified from span dimensions at ranks 5..24:",
          thresholds,flush=True)
    if q==3 and mask==2:
        print("square-only tail cuts for G(-t), including the last sign:",examples,flush=True)

for q in (3,5,7):
    pts,C,D = geometry(q,23)
    for mask in (2,1,3,6,7):
        tail(q,mask,pts,C,D)
```
