```python
from math import comb, gcd, lcm
from functools import reduce
from time import monotonic

# Extend the all-orders search above rank 80. Certify the whole real
# parameter interval m >= 1 when possible, not just its integer points.
R = 128
priority = [128, 96, 112] + list(range(81, 128)) + list(range(19, 81))
ranks = list(dict.fromkeys(priority))
samples = {r: [] for r in ranks}
basis = {r: [[comb(r-1-2*i, j-i) for i in range(j)]
             for j in range((r-1)//2+1)] for r in ranks}
start = monotonic()

for m in range(1, R+2):
    c, T = [1], [[1]]
    for r in range(1, R+1):
        a = 1+(r-1)*m
        c = [a*v+w for v,w in zip(c+[0], [0]+c)]
        lo, hi = [0]*r, [0]*(r+1)
        for k, p in enumerate(T):
            ck, gap = c[k], r-k
            for j, v in enumerate(p):
                w = ck*v
                lo[j] += w
                hi[j+gap] += w
        tr, running = [0]*r, 0
        for j in range(1, r):
            running += lo[j-1]-hi[j]
            tr[j] = running
        T.append(tr)
        if r in samples and m <= r+1:
            h = [x+y for x,y in zip(lo,tr)]
            assert h == h[::-1] and h[0] == c[0]
            g = []
            for j, row in enumerate(basis[r]):
                g.append(h[j]-sum(a*b for a,b in zip(row,g)))
            samples[r].append(g)
print("exact parameter samples ready", flush=True)

def interpolate(vals):
    dif, a, fac = list(vals), [], 1
    for j in range(len(vals)):
        if j:
            fac *= j
        q, rem = divmod(dif[0], fac)
        assert not rem
        a.append(q)
        dif = [y-x for x,y in zip(dif,dif[1:])]
    p = [a[-1]]
    for j in range(len(a)-2,-1,-1):
        p = [a[j]-j*p[0]] + [x-j*y for x,y in zip(p,p[1:])] + [p[-1]]
    return p

def bernstein(r):
    # For u=m-1 and t=u/(1+u), turn Gamma(1+u,z) into
    # (1-t)^(r-1) Gamma(1/(1-t),z). Its jth Bernstein row is
    # [u^j]Gamma(1+u,z)/binom(r-1,j). One common scale clears denominators.
    n = r-1
    co = []
    for vals in zip(*samples[r]):
        p = interpolate(vals[:-1])
        v = 0
        for a in reversed(p):
            v = v*r+a
        assert v == vals[-1]
        co.append(p)
    binoms = [comb(n,j) for j in range(n+1)]
    scale = lcm(*binoms)
    return [tuple((scale//b)*v for v in row)
            for b,row in zip(binoms,zip(*co))]

def split(b):
    n = len(b)-1
    left, right = [], []
    for j in range(n+1):
        left.append(tuple(v << (n-j) for v in b[0]))
        right.append(tuple(v << (n-j) for v in b[-1]))
        b = [tuple(x+y for x,y in zip(p,q)) for p,q in zip(b,b[1:])]
    return left,right[::-1]

def common(b,r,depth):
    d = (r-1)//2
    if not all(p[0]>0 and p[-1]>0 for p in b):
        return None
    pp = []
    for i in (0,len(b)-1,*range(1,len(b)-1)):
        g = reduce(gcd,b[i])
        pp.append([v//g for v in reversed(b[i])])
    for bits in ((3,5) if depth == 0 else (3,5,6)):
        points, goal = [], -1
        for e in range(-r-3,18):
            for a in range(1<<bits, 2<<bits):
                s = max(0,bits-e)
                u = -(a << max(0,e-bits))
                k = min(s,(a & -a).bit_length()-1)
                u, s = u >> k, s-k
                for p in pp:
                    v, shift = p[0], s
                    for coeff in p[1:]:
                        v = v*u+(coeff << shift)
                        shift += s
                    if v*goal <= 0:
                        break
                else:
                    points.append((u,s))
                    goal = -goal
                    if len(points) == d-1:
                        return points
        if monotonic()-start > 247:
            raise TimeoutError
    return None

def certify(b,r,depth=0,cell=0):
    if monotonic()-start > 247:
        raise TimeoutError
    pts = common(b,r,depth)
    if pts is not None:
        return [(depth,cell,pts)]
    if depth == 5:
        return None
    left,right = split(b)
    l = certify(left,r,depth+1,2*cell)
    if l is None:
        return None
    u = certify(right,r,depth+1,2*cell+1)
    return None if u is None else l+u

done, missing = [], []
for r in ranks:
    try:
        cert = certify(bernstein(r),r)
    except TimeoutError:
        break
    if cert is None:
        missing.append(r)
        print("rank",r,"common-separator test inconclusive",flush=True)
    else:
        done.append(r)
        print("rank",r,"every real m>=1 certified, (dyadic depth,cell):",
              [(a,b) for a,b,_ in cert],flush=True)
        if r == 128 and len(cert) <= 4:
            print("rank 128 separators (u,s) denoting u/2^s:",cert,flush=True)
print("certified ranks:",sorted(done),"inconclusive ranks:",missing,flush=True)
```
