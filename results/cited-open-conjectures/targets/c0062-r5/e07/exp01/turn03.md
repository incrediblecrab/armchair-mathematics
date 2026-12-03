```python
from collections import Counter
from functools import cache
from itertools import accumulate, product
from time import monotonic
import numpy as np

@cache
def splits(m, d):
    if not m:
        return ((),) if not d else ()
    return tuple((i,) + z for i in range(d + 1) for z in splits(m - 1, d - i))

def dominates(b, a):
    return all(x >= y for x, y in zip(accumulate(b), accumulate(a)))

@cache
def edges(b, e):
    A, m = e[:-1], e[-1]
    d = m - b[-1]
    assert sum(b) == sum(e) and 0 <= d <= 2
    cs, fs = [], []
    for z in splits(len(A), d):
        c = tuple(x-y for x, y in zip(b, z))
        if all(x >= y for x, y in zip(c, b[1:])) and dominates(c, A):
            cs.append(c)
    for h in range(1, d+1):
        for z in splits(len(A), h):
            f = tuple(x+y for x, y in zip(A, z)) + (m-h,)
            if all(x >= y for x, y in zip(A, f[1:])) and dominates(b, f):
                fs.append(f)
    return cs, fs

@cache
def cells(a):
    return tuple((i, j, x-j-1, sum(y > j for y in a[i+1:]))
                 for i, x in enumerate(a) for j in range(x))

# Counters encode products of (1-t^h) to signed integer powers.
@cache
def hook(e, k):
    v = Counter(u+1+k*l for i,j,u,l in cells(e))
    v[1] -= sum(e)
    return v

@cache
def wh_strip(b, c):
    v = Counter()
    for i, y in enumerate(c):
        for j in range(b[i]-y):
            v[b[i]-b[i+1]-j] += 1
            v[j+1] -= 1
    return v

@cache
def mac_strip(f, A, k):
    v = Counter()
    touched = {j for x,y in zip(f,A+(0,)) for j in range(y,x)}
    for i,j,u,l in cells(A):
        if A[i] == f[i] or j in touched:
            continue
        w = f[i]-j-1
        for h in (u+k*(l+1), w+1+k*l):
            v[h] += 1
        for h in (w+k*(l+1), u+1+k*l):
            v[h] -= 1
    return v

one = np.array([1], dtype=object)

def mulbin(p, h):
    y = np.zeros(len(p)+h, dtype=object)
    y[:len(p)] = p
    y[h:] -= p
    return y

def divbin(p, h):
    if len(p) == 1 and not p[0]:
        return p
    n = len(p)
    assert n > h
    y = np.zeros(n + (-n)%h, dtype=object)
    y[:n] = p
    z = y.reshape(-1,h)
    np.add.accumulate(z, axis=0, out=z)
    assert not any(y[n-h:n]), ("nonzero remainder", h)
    return y[:n-h]

def combine(terms):
    den = Counter()
    for sign, p, w in terms:
        for h,v in w.items():
            den[h] = max(den[h], -v)
    total = None
    for sign, p, w in terms:
        num = den.copy()
        num.update(w)
        for h,n in num.items():
            assert h > 0 and n >= 0
            for _ in range(n):
                p = mulbin(p, h)
        if total is None:
            total = p.copy() if sign == 1 else -p
        else:
            if len(total) < len(p):
                tmp = np.zeros(len(p),dtype=object)
                tmp[:len(total)] = total
                total = tmp
            if sign == 1:
                total[:len(p)] += p
            else:
                total[:len(p)] -= p
    n = len(total)
    while n > 1 and not total[n-1]:
        n -= 1
    total = total[:n]
    for h in sorted(den, reverse=True):
        for _ in range(den[h]):
            total = divbin(total, h)
    return total

def solve(b, a, k):
    @cache
    def F(b, e):
        H = hook(e,k)
        if b == e:
            return combine([(1,one,H)])
        A = e[:-1]
        cs, fs = edges(b,e)
        terms = []
        for c in cs:
            w = H.copy()
            w.subtract(hook(A,k))
            w.update(wh_strip(b,c))
            terms.append((1,F(c,A),w))
        for f in fs:
            w = H.copy()
            w.subtract(hook(f,k))
            w.update(mac_strip(f,A,k))
            terms.append((-1,F(b,f),w))
        return combine(terms)
    p = F(b,a)
    F.cache_clear()
    return list(map(int,p))

all_cases = all_positive = all_negative = 0
for r, alphabet in [(5,(0,1,2)), (6,(0,2))]:
    for k in (5,7,11):
        start = monotonic()
        hist = Counter()
        positive = internal_zeros = wrong_degree = negative = 0
        tops, sizes = [], []
        for g in product(alphabet, repeat=r-1):
            a = tuple(2 + sum(g[i:]) for i in range(r))
            b = (a[0]+2,) + a[1:-1] + (0,)
            p = solve(b,a,k)
            nz = [d for d,c in enumerate(p) if c]
            assert nz, (a,b,k,"identically zero")
            lo, hi = nz[0], nz[-1]
            neg = [(d,p[d]) for d in nz if p[d] < 0]
            if neg:
                print("CANDIDATE", dict(lambda_prime=a,mu_prime=b,k=k,
                                        degree=neg[0][0],coefficient=neg[0][1]), flush=True)
            negative += len(neg)
            positive += len(nz)-len(neg)
            internal_zeros += hi-lo+1-len(nz)
            D = k*sum(i*x for i,x in enumerate(a)) + sum(x*(x-1)//2 for x in b)
            wrong_degree += hi != D
            hist[lo,p[lo],p[hi]] += 1
            tops.append(hi)
            sizes.append(sum(a))
            if g == (2,)*(r-1) and k == 11:
                mid = (lo+hi)//2
                print("EXAMPLE",dict(a=a,b=b,k=k,low=(lo,p[lo:lo+5]),
                                     high=(hi,p[-5:]),mid=(mid,p[mid]),
                                     at_one=sum(p)),flush=True)
        print("GROUP",dict(r=r,k=k,cases=len(tops),sizes=(min(sizes),max(sizes)),
                           degrees=(min(tops),max(tops)),positive=positive,
                           negative=negative,internal_zeros=internal_zeros,
                           wrong_degree=wrong_degree,edge_hist=dict(hist),
                           seconds=round(monotonic()-start,2)),flush=True)
        all_cases += len(tops)
        all_positive += positive
        all_negative += negative
print("TOTAL",dict(cases=all_cases,positive=all_positive,negative=all_negative),flush=True)
```
