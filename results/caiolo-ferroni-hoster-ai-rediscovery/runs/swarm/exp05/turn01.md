```python
from functools import cache
from math import comb, gcd
from time import monotonic

@cache
def gaussian(j, i):
    if i == 0 or i == j:
        return 1
    return gaussian(j-1, i-1) + (gaussian(j-1, i) << i)

@cache
def Q(d):
    return tuple((-1)**h * comb(d-h, h) for h in range(d//2 + 1))

@cache
def polynomial(p, j, circuit, final=False):
    r = p+j
    # Group lower-flat contributions by rank gap before multiplying by Q.
    groups = {r: [1]}
    for b in range(1, p+1):
        ways = comb(p + int(circuit and b < p), b)
        for i in range(j+1):
            d = r-b-i
            if not d:
                continue
            n = (ways * gaussian(j, i)) << (b*(j-i))
            a = polynomial(b, i, circuit and b == p)
            if d not in groups:
                groups[d] = [0]*len(a)
            for h, x in enumerate(a):
                groups[d][h] += n*x
    v = [0]*((r-int(final))//2+1)
    for d, group in groups.items():
        for h, x in enumerate(Q(d-int(final))):
            s = x if d % 2 else -x
            for t, y in enumerate(group):
                v[h+t] += s*y
    return tuple(v)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [x//g for x in a]

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        r = a[:]
        while len(r) >= len(b):
            shift = len(r)-len(b)
            c, l = r[-1], b[-1]
            h = gcd(c, l)
            mult = abs(l)//h
            sub = c//h if l > 0 else -c//h
            r = [x*mult for x in r]
            for i, x in enumerate(b):
                r[shift+i] -= sub*x
            while r and not r[-1]:
                r.pop()
        a, b = b, primitive([-x for x in r])
    def variations(xs):
        signs = [x > 0 for x in xs if x]
        return sum(x != y for x, y in zip(signs, signs[1:]))
    return (variations([s[-1]*(-1)**(len(s)-1) for s in chain]),
            variations([s[0] for s in chain]), len(chain[-1])-1)

t0 = monotonic()
def check(m, k):
    g = polynomial(m-1, k, True, True)
    d = len(g)-1
    v, w, gcddeg = sturm(g)
    if not (all(x > 0 for x in g) and v-w == d and gcddeg == 0):
        print("INSPECT", (m,k), "gamma ascending", g,
              "Sturm V(-inf),V(0),gcd degree", (v,w,gcddeg), flush=True)
        raise SystemExit
    return d,v,w

g = polynomial(4,2,True,True)
print("(5,2) gamma ascending:", g, "discriminant:", g[1]**2-4*g[0]*g[2], flush=True)
done = set()
for offset in (2,3):
    results = []
    for m in range(5, 21+offset):
        k = m-offset
        results.append(check(m,k))
        done.add((m,k))
    print("k=m-%d, m=5..%d: (degree,V(-inf),V(0)):" % (offset,20+offset),
          results, flush=True)
print("diagonal seconds", round(monotonic()-t0,2), flush=True)
for m in range(5,24):
    for k in range(2,21):
        if (m,k) not in done:
            check(m,k)
            done.add((m,k))
    print("rectangle complete through m =", m, "cumulative pairs =", len(done),
          "seconds =", round(monotonic()-t0,2), flush=True)
```

