```python
from bisect import bisect_left
from itertools import combinations
from math import comb
from time import monotonic

# Unrestricted block positions. If three nonzero first-moment terms sum
# to zero, the lone sign has magnitude L=b+c, where b>=c>0. Enumerate
# only opposite-sign magnitudes L/2 <= b < L; look up c without loss.
mask = (1 << 96) - 1

def search(N):
    sides = [[], []]
    zero = None
    w = 1
    for d in range(1, N//2):
        w = w*(N-d+1)//d
        x = (N-2*d)**2-N
        if x == 0:
            assert zero is None
            zero = d
        else:
            sides[(d & 1) ^ (x < 0)].append((w*abs(x), d))

    data = []
    for side in sides:
        side.sort()
        mag = [v for v,d in side]
        res = [v & mask for v in mag]
        bins = {}
        for j,r in enumerate(res):
            bins.setdefault(r, []).append(j)
        data.append((mag, res, [d for v,d in side], bins))

    found = set()
    def accept(a,b,c):
        ds = tuple(sorted((a,b,c)))
        if min(ds[1]-ds[0], ds[2]-ds[1]) >= 2:
            found.add(ds)

    visits = 0
    for sign in (0,1):
        Ms,Rs,Ds,_ = data[sign]
        ms,rs,ds,bins = data[1-sign]
        lo = hi = 0
        for L,R,D in zip(Ms,Rs,Ds):
            lo = bisect_left(ms, (L+1)//2, lo)
            hi = bisect_left(ms, L, max(lo,hi))
            visits += hi-lo
            for j in range(lo,hi):
                ix = bins.get((R-rs[j]) & mask)
                if ix is not None:
                    for k in ix:
                        if ms[j]+ms[k] == L:
                            accept(D,ds[j],ds[k])
            if zero is not None and sign == 0:
                for k in bins.get(R, ()):
                    if ms[k] == L:
                        accept(D,ds[k],zero)
    return found,visits

def moments(N,ds):
    n = N-1
    left = {k for d in ds for k in (d-1,d)}
    supp = left | {n-k for k in left}
    assert len(supp) == 12
    terms = [(k, (-1)**k*comb(n,k)) for k in sorted(supp)]
    return [sum(v*k**j for k,v in terms) for j in range(5)]

def sums(N,ds):
    a = b = 0
    for d in ds:
        z = (N-2*d)**2
        w = (-1)**d * comb(N,d)
        a += w*(z-N)
        b += w*(z*z-3*(N-1)*z-N)
    return a,b

for N in range(12,66,2):
    vs = [(-1)**d*comb(N,d)*((N-2*d)**2-N) for d in range(N//2)]
    brute = {(a,b,c) for a,b,c in combinations(range(1,N//2),3)
             if min(b-a,c-b)>=2 and vs[a]+vs[b]+vs[c]==0}
    assert search(N)[0] == brute
assert sums(12,(1,3,5)) == (0,0) and moments(12,(1,3,5)) == [0]*5

start = monotonic()
tot = [0]*6
examples = []
last = None
for N in range(8194, 20481, 2):
    first,visits = search(N)
    hits = 0
    for ds in sorted(first):
        A,B = sums(N,ds)
        assert A == 0
        if len(examples) < 8:
            examples.append((N-1,ds,B % 1000000007))
        if B == 0:
            cert = moments(N,ds)
            assert cert == [0]*5 and N > 12
            print("COUNTEREXAMPLE: n, block endpoints, raw m0..m4:",
                  N-1,ds,cert,flush=True)
            hits += 1
    for i,v in enumerate((1,comb(N//2-3,3),visits,bool(first),len(first),hits)):
        tot[i] += v
    last = N-1
    if monotonic()-start > 247:
        break
print("Every odd n in the inclusive interval:",(8193,last))
print("[dimensions, admissible unrestricted triples, two-magnitude band visits,"
      " dimensions with P1 zero, exact P1-zero triples, exact joint zeros]:",tot)
print("First P1 zeros (n, endpoints, unscaled S3 mod 1000000007):",examples)
```
