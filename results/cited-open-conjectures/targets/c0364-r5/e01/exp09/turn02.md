```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb
from time import monotonic
import numpy as np

start = monotonic()

@lru_cache(maxsize=180000)
def lower(h1, h2, h3, h4, x, y, z):
    s2, s3 = x+y, x+y+z
    count = 0
    for v in range(h3, h2+1):
        k = min(s3-v, s2) - max(v, s2-v, x, y)
        lo = max(h4, s3-v-h1)
        hi = min(h3, s3-v-h2, k)
        if lo <= hi:
            count += (hi-lo+1)*(2*k+2-lo-hi)//2
    return count

@lru_cache(maxsize=180000)
def K(shape, d):
    A, B, C, D = shape
    x, y, z, u, v = d
    if A < x or A+B < x+y or A+B+C < x+y+z:
        return 0
    if not v:
        return lower(A, B, C, D, x, y, z)
    s4 = x+y+z+u
    ans = 0
    for h4 in range(max(0, D-v), min(D, u)+1):
        for h3 in range(max(D, C-v), min(C, s4-h4-x-y)+1):
            rem = s4-h3-h4
            for h2 in range(max(C, rem-A), min(B, rem-max(B, x))+1):
                ans += lower(rem-h2, h2, h3, h4, x, y, z)
    return ans

def desc(xs):
    return tuple(sorted(xs, reverse=True))

@lru_cache(maxsize=20000)
def terms(a, m):
    # Each surviving permutation is a decomposition into consecutive blocks.
    out = Counter()
    for mask in range(16):
        d = []
        first = 0
        for i in range(5):
            if i == 4 or mask & (1 << i):
                merges = i-first
                d.append(m*sum(a[first:i+1])-(m-1)*merges)
                d.extend([m-1]*merges)
                first = i+1
        out[desc(d)] += (-1)**(4-mask.bit_count())
    return [(d,w) for d,w in out.items() if w]

def F(a, mu, m):
    if not m:
        return 1
    shape = tuple(m*t for t in mu)
    return sum(w*K(shape,d) for d,w in terms(a,m))

def cert(a, mu, m):
    lam = tuple(sum(t-1 for t in a[i+1:]) for i in range(5))
    nu = tuple(t+s for t,s in zip(a,lam))
    shape = tuple(m*t for t in mu)
    print("CERT a lambda mu nu M", a, lam, mu, nu, m,
          "terms (sorted d, sign multiplicity, K)",
          [(d,w,K(shape,d)) for d,w in terms(a,m)], flush=True)

def multisets(n, length=5, lo=2):
    if length == 1:
        if n >= lo:
            yield (n,)
    else:
        for i in range(lo, n//length+1):
            for rest in multisets(n-i, length-1, i):
                yield (i,)+rest

linear = tuple(2*m+1 for m in range(7))
triangle = tuple(comb(m+2,2) for m in range(7))
assert tuple(F((2,2,2,2,4), (5,5,1,1), m) for m in range(7)) == triangle

# No bound on any individual row apart from the total-size cutoff.
tot_tested = 0
tot_laws = Counter()
classes = Counter()
examples = {}
for n in range(10, 41):
    if monotonic()-start > 210:
        break
    mus = [(n-b-c-1,b,c,1) for b in range(1,n//2+1)
           for c in range(1,min(b,n-1-2*b)+1) if b+c>3]
    hits = []
    tested = 0
    for a0 in multisets(n):
        perms = sorted(set(permutations(a0)))
        tested += len(perms)*len(mus)
        # Reversing the ribbon reverses the blocks without changing any
        # sorted determinant content, for every M.
        orders = [a for a in perms if a <= a[::-1]]
        edge = sorted({tuple(sorted((a0[i],a0[j])))
                       for i in range(5) for j in range(i+1,5)})
        index = {e:i for i,e in enumerate(edge)}
        merged = []
        for x,y in edge:
            d = list(a0)
            d.remove(x)
            d.remove(y)
            merged.append(desc(d+[x+y,0]))
        paths = np.zeros((len(orders),len(edge)), dtype=np.int64)
        for i,a in enumerate(orders):
            for x,y in zip(a,a[1:]):
                paths[i,index[min(x,y),max(x,y)]] += 1
        # At M=1 two merges leave at most three letters, impossible for
        # a four-row target. Only the identity and one-edge merges count.
        base = np.array([K(mu,a0[::-1]) for mu in mus], dtype=np.int64)
        costs = np.array([[K(mu,d) for mu in mus] for d in merged], dtype=np.int64)
        values = base - paths @ costs
        for i,j in zip(*np.where(values == 3)):
            hits.append((orders[i],mus[j]))
    assert tested == comb(n-6,4)*len(mus)
    seq = {h:[1,3] for h in hits}
    for m in range(2,7):
        for a,mu in hits:
            s = seq[a,mu]
            s.append(F(a,mu,m))
            if tuple(s) not in (linear[:m+1],triangle[:m+1]):
                print("MISMATCH", a, mu, s, flush=True)
                cert(a,mu,1)
                for j in range(2,14):
                    if F(a,mu,j) not in (2*j+1,comb(j+2,2)):
                        cert(a,mu,j)
                        break
                raise SystemExit
    laws = Counter()
    for (a,mu),s in seq.items():
        w = 1 if a == a[::-1] else 2
        law = "linear" if tuple(s)==linear else "triangular"
        b,c = mu[1:3]
        kind = "b=c" if b==c else "c=1" if c==1 else "1<c<b"
        laws[law] += w
        classes[law,kind] += w
        examples.setdefault((law,kind),(a,mu,tuple(s)))
    tot_tested += tested
    tot_laws.update(laws)
    print("size", n, "ordered triples", tested, "laws", dict(laws),
          "cumulative seconds", round(monotonic()-start,1), flush=True)
    K.cache_clear()
    lower.cache_clear()
    terms.cache_clear()

print("TOTAL ordered triples", tot_tested, "laws", dict(tot_laws),
      "hits by target class", dict(classes), flush=True)
for k,(a,mu,s) in examples.items():
    print("first example", k, a, mu, s, flush=True)
    cert(a,mu,2)
```
