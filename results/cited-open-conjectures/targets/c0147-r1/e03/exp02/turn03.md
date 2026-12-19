```python
from collections import Counter
from itertools import accumulate
from time import monotonic

def times(a, factors):
    for j, h in factors.items():
        assert j > 0
        if not h or j >= len(a):
            continue
        if h > 0:
            for _ in range(h):
                a[j:] = [x-y for x, y in zip(a[j:], a)]
        else:
            for _ in range(-h):
                if j == 1:
                    a = list(accumulate(a))
                else:
                    for i in range(j, len(a)):
                        a[i] += a[i-j]
    return a

def exponents(u, i, j, k):
    arm = u[i]-j
    leg = int(i == 0 and j <= u[1])
    return arm+k*(leg+1), arm+1+k*leg

def add_range(f, start, length, sign):
    for j in range(start, start+length):
        f[j] += sign

def numerator(r, A, K):
    # First apply the two-variable alternant, then the remaining
    # (x1-z)(x2-z). This groups the original six statistics into three.
    mu = (2*r, r)
    top = A+4*r*K
    total = [0]*(top+1)
    for i, j, sign in ((r,r,1), (r+1,r,-1), (r+1,r+1,1)):
        for a in range(r, 2*r+1):
            b = i+j-a
            if not (0 <= b <= r and b <= j <= i <= a):
                continue
            nu = (a,b)
            f = Counter()
            newcols = set(range(b+1,r+1)) | set(range(a+1,2*r+1))
            for row in (0,1):
                if mu[row] == nu[row]:
                    continue
                for col in range(1,nu[row]+1):
                    if col in newcols:
                        continue
                    s,t = exponents(nu,row,col,K)
                    h,g = exponents(mu,row,col,K)
                    f.update((s,g))
                    f.subtract((t,h))
            # P_(a,b)=(x1*x2)^b P_(a-b). Lemma 3.6 and Schur
            # Cauchy give (q;q)_(a-b)/(q^K;q)_(a-b) times
            # s_(m,l)(1,q,...,q^(K-1)), m=i-b, l=j-b.
            m,l = i-b,j-b
            add_range(f,1,a-b,1)
            add_range(f,K,a-b,-1)
            f[m-l+1] += 1
            add_range(f,K,m,1)
            add_range(f,K-1,l,1)
            add_range(f,1,m+1,-1)
            add_range(f,1,l,-1)
            term = times([1]+[0]*(top-l), f)
            if sign == 1:
                total[l:] = [x+y for x,y in zip(total[l:],term)]
            else:
                total[l:] = [x-y for x,y in zip(total[l:],term)]
    hook = Counter(exponents(mu,i,j,K)[0] for i,w in enumerate(mu) for j in range(1,w+1))
    total = times(total,hook)
    assert total == [(-1)**(3*r)*x for x in reversed(total)]
    return [(e%K,e//K,v) for e,v in enumerate(total) if v]

def section(B, n, k, end):
    p = [0]*(end+1)
    for i,j,v in B:
        e = i+k*j
        if e <= end:
            p[e] += v
    for _ in range(n):
        p = list(accumulate(p))
    return p

def diffheads(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

def experiment(r):
    start = monotonic()
    n = 3*r
    N = n-1
    A = (5*r*r-3*r)//2
    K = A+1
    B = numerator(r,A,K)
    rows = []
    tested = positive = 0
    for k in range(1,K+N+1):
        D = A+4*r*k-n
        end = D//2 if k < K else (2*r+1)*k-1
        p = section(B,n,k,end)
        if k == 1:
            assert not any(p)
        else:
            if min(p) < 0:
                d = next(i for i,v in enumerate(p) if v < 0)
                print("NEGATIVE r,k,d,C:",r,k,d,p[d],flush=True)
                return False
            assert not any(p[:r]) and p[r] == 1 and min(p[r:]) >= 1
        if k == 2:
            # Independent result from Cauchy in the dual two variables:
            # C = q^r [r+1] * product of the dual q-hook factors.
            f = Counter(exponents((2*r,r),i,j,2)[1]
                        for i,w in enumerate((2*r,r)) for j in range(1,w+1))
            f[r+1] += 1
            f[1] -= n+1
            assert p == times([0]*r+[1]+[0]*(end-r), f)
        if k < K:
            tested += D+1
            if k != 1:
                positive += D+1-2*r
        else:
            rows.append(p)
    stats = Counter()
    for m in range(2*r+1):
        for b in range(A):
            ds = list(diffheads([p[m*(K+x)+b] for x,p in enumerate(rows)]))
            if min(ds) < 0:
                print("UNCERTIFIED window (not a counterexample)",r,m,b,flush=True)
                return False
            if m == 0 and b < r:
                assert not any(ds)
            else:
                assert ds[0] > 0
            stats["window positive"] += len(ds)-ds.count(0)
            stats["window zero"] += ds.count(0)
        xd = [list(diffheads([rows[x+y][m*(K+x+y)+A+x]
                              for x in range(N+1-y)])) for y in range(N+1)]
        assert xd[0][0] > 0
        for a in range(N+1):
            ds = list(diffheads([v[a] for v in xd[:N+1-a]]))
            if min(ds) < 0:
                print("UNCERTIFIED gap (not a counterexample)",r,m,a,flush=True)
                return False
            stats["gap positive"] += len(ds)-ds.count(0)
            stats["gap zero"] += ds.count(0)
    print("ALL k: r,A,#B, finite degrees, finite positive =",r,A,len(B),tested,positive,
          "Newton signs",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    return True

for r in (13,14,15,16):
    if not experiment(r):
        break
```
