```python
from collections import Counter, defaultdict
from itertools import permutations
from math import prod
import sympy as sp

h, N, n = 2, 6, 18
mu = (8, 8, 1, 1)
levels = Counter(j + h*i for i, w in enumerate(mu) for j in range(w))
packed = Counter(r for d, a in levels.items()
                 for r in range(d//h - a + 1, d//h + 1))
rho = tuple(packed[i] for i in range(N))
assert rho == (5, 5, 4, 2, 2, 0)
S = sum((i+1)*w for i, w in enumerate(rho))
A = sum(w*(w-1)//2 for w in rho)
D = h*S + A - n
bs = [h*(1 + sum(v > j for v in rho[i+1:])) - (w-1-j)
      for i,w in enumerate(rho) for j in range(w)]
assert min(bs) > 0
print("level counts", sorted(levels.items()), "rho", rho,
      "cell multiplicities h*(leg+1)-arm", sorted(Counter(bs).items()), "D", D)

def parts(s, k, cap):
    if k == 0:
        if s == 0:
            yield ()
        return
    for a in range(min(s, cap), (s+k-1)//k-1, -1):
        for b in parts(s-a, k-1, a):
            yield (a,) + b

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def addto(a, b, c=1, shift=0):
    if not b or not c:
        return
    a.extend([0]*max(0, len(b)+shift-len(a)))
    for i, x in enumerate(b):
        a[i+shift] += c*x

def divexact(a, b):
    a, b = trim(a[:]), trim(b[:])
    assert b
    z = [0]*max(0, len(a)-len(b)+1)
    for k in range(len(z)-1, -1, -1):
        z[k], r = divmod(a[k+len(b)-1], b[-1])
        assert r == 0, (a, b, k)
        for j, v in enumerate(b):
            a[k+j] -= z[k]*v
    assert not any(a), (a, b)
    return trim(z)

top = [0]*A + [1]
for b in bs:
    z = []
    for j in range(b):
        addto(z, top, shift=j)
    top = z

delta = tuple(range(N-1, -1, -1))
perms = [(v, (-1)**sum(v[i]<v[j] for i in range(N) for j in range(i+1,N)))
         for v in permutations(delta)]
eR = Counter(rho[i]+h*i for i in range(N))
alltargets = list(parts(n,N,n))
active = [v for v in alltargets if all(sum(v[:i]) <= sum(rho[:i])
                                       for i in range(1,N+1))]
mon, sch = {}, {}
for lam in active:
    # Extract x^(lam+delta) from Delta*m_nu and Delta*q^(h*(N-1))*D_1*m_nu.
    C, B = Counter(), defaultdict(Counter)
    for v, sign in perms:
        if v == delta:
            continue
        alpha = tuple(lam[i]+delta[i]-v[i] for i in range(N))
        if min(alpha) < 0:
            continue
        nu = tuple(sorted(alpha,reverse=True))
        if nu not in mon:
            continue
        C[nu] += sign
        for i in range(N):
            B[nu][alpha[i]+h*(N-1-v[i])] += sign
    if lam == rho:
        mon[lam] = top
    else:
        num = []
        for nu, coeffs in B.items():
            for e, v in eR.items():
                coeffs[e] -= C[nu]*v
            for e, v in coeffs.items():
                addto(num, mon[nu], v, e)
        den = [0]*(n+h*N+1)
        for e,v in eR.items():
            den[e] += v
        for i in range(N):
            den[lam[i]+h*i] -= 1
        mon[lam] = divexact(num,den)
    p = mon[lam][:]
    for nu,c in C.items():
        addto(p,mon[nu],c)
    sch[lam] = trim(p)
    full = sch[lam]+[0]*(D+1-len(sch[lam]))
    assert len(full)==D+1 and full==full[::-1]

six = [l for l in alltargets if l[-1]]
live = {l:sch[l] for l in six if sch.get(l)}
negative = [(l,d,x) for l,p in live.items() for d,x in enumerate(p) if x<0]
print("six-row total, dominated, nonzero", len(six), sum(l in sch for l in six), len(live))
print("positive degree entries", sum(x>0 for p in live.values() for x in p),
      "negatives", negative)
q = sp.symbols("q")
def poly(p):
    return sp.Poly.from_list(p[::-1], q, domain=sp.ZZ)
g = sp.gcd_list([poly(p).as_expr() for p in live.values()])
g = sp.Poly(g,q)
print("common factor:",sp.factor(g.as_expr()))
print("Each row: target, start degree of full coefficient, center coefficient,",
      "quotient by common factor (initial zeros removed; only lower half, reflect).")
for l,p in live.items():
    u = [int(x) for x in reversed(poly(p).exquo(g).all_coeffs())]
    a = next(i for i,x in enumerate(u) if x)
    v = u[a:]
    assert v == v[::-1]
    print(l, next(i for i,x in enumerate(p) if x), p[D//2],
          "q^%d * pal(deg=%d):"%(a,len(v)-1), v[:(len(v)+1)//2])
```
