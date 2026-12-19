```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="macdonald_gap2_", dir="."))
source = r'''
from functools import cache
from itertools import accumulate, product
from collections import Counter
import numpy as np
from time import monotonic

@cache
def weak(n, d):
    if n == 0:
        return ((),) if d == 0 else ()
    return tuple((i,) + z for i in range(d + 1) for z in weak(n - 1, d - i))

def dom(b, a):
    return all(x >= y for x, y in zip(accumulate(b), accumulate(a)))

def shape(g):
    return tuple(2 + sum(g[i:]) for i in range(len(g) + 1))

def top(a):
    return (a[0] + 2,) + a[1:-1] + (0,)

@cache
def edges(b, a):
    A, m = a[:-1], a[-1]
    d = m - b[-1]
    assert 0 <= d <= 2 and sum(b) == sum(a)
    wh, mac = [], []
    for z in weak(len(A), d):
        c = tuple(x-y for x, y in zip(b, z))
        if all(x >= y for x, y in zip(c, b[1:])) and dom(c, A):
            wh.append(c)
    for h in range(1, d+1):
        for z in weak(len(A), h):
            f = tuple(x+y for x, y in zip(A, z)) + (m-h,)
            if all(x >= y for x, y in zip(A, f[1:])) and dom(b, f):
                mac.append(f)
    return tuple(wh), tuple(mac)

@cache
def cells(a):
    return tuple((i, j, x-j-1, sum(y > j for y in a[i+1:]))
                 for i, x in enumerate(a) for j in range(x))

@cache
def hook(a, k):
    v = Counter(u + 1 + k*l for i,j,u,l in cells(a))
    v[1] -= sum(a)
    return v

@cache
def whweight(b, c):
    v = Counter()
    for i, y in enumerate(c):
        for j in range(b[i] - y):
            v[b[i] - b[i+1] - j] += 1
            v[j+1] -= 1
    return v

@cache
def macweight(f, A, k):
    v = Counter()
    touched = {j for i,x in enumerate(f) for j in range((A+(0,))[i],x)}
    for i,j,u,l in cells(A):
        if A[i] == f[i] or j in touched:
            continue
        w = f[i]-j-1
        for e in (u+k*(l+1), w+1+k*l):
            v[e] += 1
        for e in (w+k*(l+1), u+1+k*l):
            v[e] -= 1
    return v

one = np.array([1], dtype=object)

def mulbin(p, h):
    y = np.zeros(len(p)+h, dtype=object)
    y[:len(p)] = p
    y[h:] -= p
    return y

def trim(p):
    n = len(p)
    while n > 1 and p[n-1] == 0:
        n -= 1
    return p[:n]

def divbin(p, h):
    if len(p) == 1 and p[0] == 0:
        return p
    n = len(p)
    assert n > h, ("not divisible", n, h)
    y = np.zeros(n + (-n)%h, dtype=object)
    y[:n] = p
    z = y.reshape(-1,h)
    np.add.accumulate(z, axis=0, out=z)
    assert not any(y[n-h:n]), ("nonzero polynomial remainder", h)
    return y[:n-h]

def combine(terms):
    den = Counter()
    for sign, p, w in terms:
        for h,v in w.items():
            if -v > den[h]:
                den[h] = -v
    total = None
    for sign, p, w in terms:
        num = den.copy()
        num.update(w)
        for h,n in num.items():
            assert n >= 0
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
    total = trim(total)
    for h in sorted(den, reverse=True):
        for _ in range(den[h]):
            total = divbin(total, h)
    return total

def solve(a, k):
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
            w.update(whweight(b,c))
            terms.append((1,F(c,A),w))
        for f in fs:
            w = H.copy()
            w.subtract(hook(f,k))
            w.update(macweight(f,A,k))
            terms.append((-1,F(b,f),w))
        return combine(terms)
    p = F(top(a),a)
    nodes = F.cache_info().currsize
    F.cache_clear()
    return p,nodes

def inspect_case(g,k):
    start = monotonic()
    a = shape(g)
    p,nodes = solve(a,k)
    supp = [i for i,x in enumerate(p) if x]
    neg = [(i,p[i]) for i in supp if p[i]<0]
    b = top(a)
    expected_top = k*sum(i*x for i,x in enumerate(a)) + sum(x*(x-1)//2 for x in b)
    return dict(g=g,k=k,n=sum(a),nodes=nodes,lo=supp[0],hi=supp[-1],
                expected_top=expected_top,ends=(p[supp[0]],p[-1]),
                gaps=supp[-1]-supp[0]+1-len(supp),neg=neg[:3],
                first=tuple(p[supp[0]:supp[0]+5]),at_one=sum(p),
                seconds=round(monotonic()-start,3))
'''
(work / "engine.py").write_text(source)
print("ENGINE", work / "engine.py", flush=True)
exec(compile(source, "engine.py", "exec"))
for g,k in [((0,0,0,0),5), ((1,0,2,1),7), ((2,2,2,2),11),
            ((0,0,0,0,0),5)]:
    print(inspect_case(g,k), flush=True)
```
