```python
from itertools import product, accumulate
from math import comb, gcd
from functools import reduce
from collections import Counter

def primitive(f):
    f = list(f)
    while f and not f[-1]:
        f.pop()
    d = reduce(gcd, f, 0)
    return tuple(c // d for c in f)

def sturm(f):
    a = primitive(f)
    assert a and a[0]
    b = primitive([i*a[i] for i in range(1, len(a))])
    seq = [a]
    while b:
        seq.append(b)
        div = b if b[-1] > 0 else tuple(-v for v in b)
        rem = a
        while len(rem) >= len(div):
            k = len(rem) - len(div)
            g = gcd(rem[-1], div[-1])
            m, n = div[-1]//g, rem[-1]//g
            rem = primitive([m*v - (n*div[j-k] if j >= k else 0)
                             for j,v in enumerate(rem)])
        a, b = b, tuple(-v for v in rem)
    def V(s):
        s = [v > 0 for v in s if v]
        return sum(a != b for a,b in zip(s,s[1:]))
    return len(f)-len(seq[-1]), V([p[-1]*(-1)**(len(p)-1) for p in seq]), V([p[0] for p in seq])

def gamma(h):
    R = len(h)-1
    g = []
    for j in range(R//2+1):
        g.append(h[j] - sum(v*comb(R-2*i,j-i) for i,v in enumerate(g)))
    assert all(h[k] == sum(v*comb(R-2*i,k-i) for i,v in enumerate(g)
                           if 0 <= k-i <= R-2*i) for k in range(R+1))
    return tuple(g)

def from_K(q):
    fields = (q,q*q,q**4)
    B = []
    for Q in fields:
        t = [[1]]
        for n in range(1,9):
            old = t[-1]
            t.append([1]+[old[k-1]+Q**k*old[k] for k in range(1,n)]+[1])
        B.append(t)

    # In a quotient with residual block ranks b, the untruncated
    # reversed characteristic polynomial is prod_{i,h<b_i}(1-Q_i^h x).
    # In its rank-d truncation, coefficients below d are unchanged;
    # the coefficient at d is determined by vanishing at x=1.
    # Thus K/(x-1) has coefficient (-1)^(d+1) * prefix[b][j], j<d.
    prefix = {}
    for b in product(range(9),repeat=3):
        c = [1]
        for n,Q in zip(b,fields):
            for h in range(n):
                t = Q**h
                c = [c[0]] + [c[i]-t*c[i-1] for i in range(1,len(c))] + [-t*c[-1]]
        assert b == (0,0,0) or sum(c) == 0
        prefix[b] = tuple(accumulate(c))

    # H*(-bar K)=I, so H*_{0,top}=sum_{v<top} H*_{0,v} bar K_{v,top}.
    lower = {(0,0,0):(1,)}
    for a in product(range(9),repeat=3):
        n = sum(a)
        target = min(a)>=3 and len(set(a))==3
        if n==0 or (n>=18 and not target):
            continue
        ranks = list(range(9,min(n,18)+1)) if target else [n]
        out = {r:[0]*r for r in ranks}
        for i,bi in enumerate(B[0][a[0]]):
            for j,bj in enumerate(B[1][a[1]]):
                for k,bk in enumerate(B[2][a[2]]):
                    s = i+j+k
                    if s>=ranks[-1]:
                        break
                    m = bi*bj*bk
                    hv = tuple(m*c for c in lower[i,j,k])
                    pref = prefix[a[0]-i,a[1]-j,a[2]-k]
                    for r in ranks:
                        d = r-s
                        if d<=0:
                            continue
                        sign = 1 if d%2 else -1
                        h = out[r]
                        for t in range(d):
                            c = sign*pref[t]
                            for l,w in enumerate(hv):
                                h[l+t] += w*c
        if n<18:
            lower[a] = tuple(out[n])
        if target:
            for r,h in out.items():
                assert h==h[::-1] and min(h)>0
                yield a,r,tuple(h)

for q in (2,3,4,5,7,8):
    counts = Counter()
    for a,r,h in from_K(q):
        g = gamma(h)
        d = (r-1)//2
        cert = sturm(g)
        if min(g)<=0 or cert!=(d,d,0):
            print("EXCEPTION",a,r,q,"H*",h,"G",g,"G Sturm",cert,
                  "direct H* Sturm",sturm(h),flush=True)
            raise SystemExit
        counts[r] += 1
        if (a,r,q)==((3,4,5),9,2):
            assert g == (77652620204310528,3471013285131937216,18104815699449474297,
                         15438845481516457573,1127364682918989990)
            print("independent kernel checkpoint",a,r,q,"H* ascending",h,
                  "direct (square-free degree,V(-inf),V(0))",sturm(h),flush=True)
    print("q",q,"kernel reconstructions with full simple negative gamma count",sum(counts.values()),
          "by rank",sorted(counts.items()),flush=True)
```
