```python
from collections import Counter
from itertools import accumulate

def cell(shape, i, j, k):
    a = shape[i] - j
    l = sum(w >= j for w in shape[i+1:])
    return a + k*(l+1), a+1+k*l

def strip(u, v, k):
    changed_cols = {j for a,b in zip(u,v) for j in range(b+1,a+1)}
    e = Counter()
    for i,(a,b) in enumerate(zip(u,v)):
        if a != b:
            for j in range(1,b+1):
                if j not in changed_cols:
                    s,t = cell(v,i,j,k)
                    h,g = cell(u,i,j,k)
                    e.update((s,g))
                    e.subtract((t,h))
    return e

def times_factors(a,f):
    for j,m in f.items():
        if j >= len(a):
            continue
        if m > 0:
            for _ in range(m):
                a[j:] = [s-t for s,t in zip(a[j:],a)]
        else:
            for _ in range(-m):
                if j == 1:
                    a = list(accumulate(a))
                else:
                    for i in range(j,len(a)):
                        a[i] += a[i-j]
    return a

def numerator(r):
    # B=[s_(r,r,r)]J_(2r,r)(q,t). By (2.3)-(2.4),
    # deg_q B <= A=n(mu'), deg_t B <= 4r. Thus k=A+1 separates all terms.
    mu = (2*r,r)
    A = (5*r*r-3*r)//2
    K = A+1
    top = 4*r*K+A
    paths = Counter()
    for w,x,y,z in [(1,r,r,r),(-2,r+1,r,r-1),(1,r+2,r-1,r-1),
                    (1,r+1,r+1,r-2),(-1,r+2,r,r-2)]:
        if z < 0:
            continue
        for a in range(r,2*r+1):
            b = x+y-a
            if 0 <= b <= r and b <= x <= a:
                f = strip(mu,(a,b),K)
                f.update(strip((a,b),(x,0),K))
                paths[tuple(sorted((j,h) for j,h in f.items() if h))] += w
    total = [0]*(top+1)
    for f,w in paths.items():
        if w:
            term = times_factors([1]+[0]*top,dict(f))
            total = [x+w*y for x,y in zip(total,term)]
    hook = Counter(cell(mu,i,j,K)[0] for i,u in enumerate(mu) for j in range(1,u+1))
    total = times_factors(total,hook)
    assert total == [(-1)**(3*r)*v for v in reversed(total)]
    return [(e%K,e//K,v) for e,v in enumerate(total) if v]

def specialize(B,r,k):
    A = (5*r*r-3*r)//2
    D = A+4*r*k-3*r
    p = [0]*(D+3*r+1)
    for i,j,v in B:
        p[i+k*j] += v
    for _ in range(3*r):
        p = list(accumulate(p))
    assert not any(p[D+1:])
    p = p[:D+1]
    assert p == p[::-1]
    return p

def diffs(a):
    while a:
        yield a[0]
        a = [y-x for x,y in zip(a,a[1:])]

def experiment(r):
    B = numerator(r)
    A = (5*r*r-3*r)//2
    K = A+1
    N = 3*r-1
    finite = Counter()
    rows = []
    for k in range(1,K+N+1):
        p = specialize(B,r,k)
        if k == 1:
            assert not any(p)
        if k == 2:
            # Independent Cauchy-kernel check: the largest y1 exponent in
            # s_(r^3)(y1,q*y1,y2,q*y2) is 2r, with coefficient q^r [r+1] y2^r.
            mu = (2*r,r)
            f = Counter(cell(mu,i,j,k)[1] for i,u in enumerate(mu) for j in range(1,u+1))
            f[r+1] += 1
            f[1] -= 3*r+1
            assert p == times_factors([0]*r+[1]+[0]*(len(p)-1-r),f)
        if min(p) < 0:
            d = next(d for d,v in enumerate(p) if v < 0)
            print("COUNTEREXAMPLE r,k,d,C =",r,k,d,p[d],flush=True)
            return False
        if k < K:
            finite.update({"tested":len(p),"positive":sum(v>0 for v in p)})
        else:
            rows.append(p)

    # For k>=K, d=mk+b, 0<=b<k. By reciprocity only m<=2r is needed.
    # A numerator term contributes v*binom(d-i-k*j+N,N) if d>=i+k*j.
    # For b<A fix b and put k=K+x. For b>=A put k=K+x+y, b=A+x.
    # In each chamber the contributing terms are fixed and total degree <=N.
    counts = Counter()
    smallest = {}
    bad = []
    def record(label,v,coord):
        counts[label, (v>0)-(v<0)] += 1
        if v>0 and (label not in smallest or v<smallest[label]):
            smallest[label] = v
        if v<0 and len(bad)<4:
            bad.append((label,coord,v))
    for m in range(2*r+1):
        for b in range(A):
            vals = [row[m*(K+x)+b] for x,row in enumerate(rows)]
            for h,v in enumerate(diffs(vals)):
                record("window",v,(m,b,h))
        # Mixed forward differences at (0,0) in the binomial basis.
        xdiffs = []
        for y in range(N+1):
            vals = [rows[x+y][m*(K+x+y)+A+x] for x in range(N+1-y)]
            xdiffs.append(list(diffs(vals)))
        for a in range(N+1):
            for b,v in enumerate(diffs([xdiffs[y][a] for y in range(N+1-a)])):
                record("gap",v,(m,a,b))
    print("r,A,#B:",r,A,len(B),"finite k<K:",dict(finite),
          "Newton sign counts:",dict(counts),"min positive:",smallest,
          "negative differences (not counterexamples):",bad,flush=True)
    return True

for r in range(1,13):
    if not experiment(r):
        break
```
