```python
from collections import Counter
from itertools import accumulate, product
from math import comb

def vectors(lo, hi, total, ballot=None):
    n = len(lo)
    if any(a > b for a, b in zip(lo, hi)):
        return
    sl, sh = [0]*(n+1), [0]*(n+1)
    for i in reversed(range(n)):
        sl[i], sh[i] = sl[i+1]+lo[i], sh[i+1]+hi[i]
    v = [0]*n
    def rec(i, used):
        if i == n:
            yield tuple(v)
            return
        a = max(lo[i], total-used-sh[i+1])
        b = min(hi[i], total-used-sl[i+1])
        if ballot is not None:
            a = max(a, ballot[i]-2*used)
        for z in range(a, b+1):
            v[i] = z
            yield from rec(i+1, used+z)
    yield from rec(0, 0)

def lr(L, w, mu, M, cap=None):
    # x_i and y_i count entries <=1 and <=2, respectively.
    n = len(L)
    assert n in (5, 6) and sum(mu) == n*w
    L = tuple(M*v for v in L)
    w *= M
    a,b,c,r = (M*v for v in mu)
    g = (w,) + tuple(L[i-1]-L[i] for i in range(1,n))
    if any(w > L[i-4]-L[i] for i in range(4,n)):
        return 0
    yl = tuple(w if i < 2 else max(0,w+L[i+2]-L[i]) if i+2<n else 0
               for i in range(n))
    yh = tuple(w if i < 2 else min(w,L[i-2]-L[i]) for i in range(n))
    count = 0
    for y in vectors(yl, yh, a+b):
        Y = tuple(accumulate(y))
        xl = tuple(w if i==0 else max(0,y[i+1]-g[i+1]) if i+1<n else 0
                   for i in range(n))
        xh = tuple(min(g[i],y[i],a-b if i==n-1 else w) for i in range(n))
        # Through row i, the number of 2s must not exceed the previous 1s.
        for x in vectors(xl,xh,a,Y):
            G = B = 0
            bounds = []
            for i in range(n):
                q = w-y[i]
                lo = max(0,w-g[i]-(y[i-1] if i else 0))
                hi = min(q,g[i+1] if i+1<n else w)
                # T_i = cumulative 4s through row i. Column strictness gives
                # lo <= T_i-T_prev <= hi. Ballotness for 3 and 4 gives
                # T_i >= G+q-B and T_i+T_prev <= G.
                need = G+q-B
                if lo>hi or (i<3 and (lo>0 or need>0)):
                    break
                if i>=3:
                    bounds.append((lo,hi,need,G))
                G += q
                B += y[i]-x[i]
            else:
                l,h,k,s = bounds[-2]
                ll,hh,kk,ss = bounds[-1]
                if r < kk:
                    continue
                A, H = max(k,r-hh), min(r-ll,ss-r)
                if n == 5:
                    prev = (0,)
                else:
                    l0,h0,k0,s0 = bounds[0]
                    prev = range(max(l0,k0),min(h0,s0,r)+1)
                for t in prev:
                    count += max(0,min(H,t+h,s-t)-max(A,t+l)+1)
                if cap is not None and count>=cap:
                    return cap
    return count

def primary():
    for a in range(1,10):
        L = tuple(i*a for i in (4,3,2,1,0))
        for b in range(1,a+1):
            for d in range(a+1):
                for r in range((3*b+1)//2+1):
                    mu = (6*a+b-d,4*a+b+d-1,3*b+1-r,r)
                    if all(s>=t for s,t in zip(mu,mu[1:])):
                        yield (a,b,d,r), L, 2*a+b, mu

def alternating(n, band):
    for p,q in product(range(1,4),repeat=2):
        gaps = tuple((p,q)[i%2] for i in range(n-1))
        L = tuple(sum(gaps[i:]) for i in range(n))
        for w in range(max(p,q)+1, p+q+min(p,q)+1):
            if (w>p+q) != (band=="triple"):
                continue
            max1 = w+sum(min(w,gi) for gi in gaps)
            max2 = 2*w+sum(min(w,L[i-2]-L[i]) for i in range(2,n))
            for excess in (0,1):
                small = max2-excess
                large = n*w-small
                for m1 in range((small+1)//2,max1+1):
                    m2 = small-m1
                    for r in range(max(0,large-m2),large//2+1):
                        mu = (m1,m2,large-r,r)
                        yield (p,q,w,excess,max1-m1,r), L, w, mu

def run(tag, cases):
    histogram, laws, examples = Counter(), Counter(), {}
    for key,L,w,mu in cases:
        c1 = lr(L,w,mu,1,4)
        histogram[c1] += 1
        if c1 != 3:
            continue
        D = 3*len(L)-9
        seq = [1,3]+[lr(L,w,mu,m) for m in range(2,D+1)]
        law = {5:"linear",6:"triangular"}.get(seq[2],"neither")
        expected = ([2*m+1 for m in range(D+1)] if law=="linear"
                    else [comb(m+2,2) for m in range(D+1)])
        if seq != expected:
            print("COUNTEREXAMPLE", tag, key, "lambda",L,"mu",mu,
                  "nu",tuple(v+w for v in L),"counts from M=0",seq,flush=True)
            raise SystemExit
        laws[law] += 1
        examples.setdefault(law,(key,L,mu,tuple(v+w for v in L),seq))
    print(tag,"tested",sum(histogram.values()),"c1 (4 means >=4)",dict(histogram),
          "laws certified",dict(laws),"first examples",examples,flush=True)
    return histogram,laws

h,z = run("primary",primary())
assert h == Counter({1:9,2:45,3:61,4:2285}) and z == Counter(triangular=61)
for n in (5,6):
    for band in ("triple","double"):
        run((n,band),alternating(n,band))
```
