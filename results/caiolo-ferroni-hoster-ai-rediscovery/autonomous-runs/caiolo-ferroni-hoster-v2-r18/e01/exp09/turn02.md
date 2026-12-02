```python
from functools import cache
from math import comb

def subs(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask

@cache
def parts(mask):
    if not mask:
        return ((),)
    h = mask & -mask
    return tuple((h | b,) + p for b in subs(mask ^ h)
                 for p in parts(mask ^ (h | b)))

def connected(b, a):
    hubs, leaves = b & 3, b & 60
    return (b.bit_count() == 1 or hubs == 1
            or (hubs == 2 and a & leaves == leaves)
            or (hubs == 3 and bool(a & leaves)))

states = []
for z in range(64):
    for p in parts(63 ^ z):
        h = next((b for b in p if b & 2), 0)
        for a in subs(h & 60):
            if all(connected(b, a) for b in p):
                states.append((6-len(p), z, p, a))
states.sort()

edges = []
exps = {}
for i, (r,z,p,a) in enumerate(states):
    contained = {s for b in p for s in subs(b)}
    row = []
    for j, (s,zz,pp,aa) in enumerate(states[:i]):
        if s == r or zz & ~z:
            continue
        en = em = ed = 0
        for b in pp:
            if b & z == b:
                if b & 2:
                    en += int(bool(b & 1))
                    em += (aa & b).bit_count()
                    ed += (b & 60 & ~aa).bit_count()
                else:
                    en += b.bit_count()-1
            elif b not in contained or (b & 2 and aa != (a & b)):
                break
        else:
            e = exps.setdefault((en,em,ed), len(exps))
            row.append((j,r-s,e))
    edges.append(row)

# Write Z(x)_{st}=(-x)^rank(s,t). Directly from the kernel and
# reduced-kernel definitions, H* = A^{-1} Z(x), where
# A_{st}=(-1)^d (1+x+...+x^d). Compute modulo x^3.
def gamma(k,m):
    n = k*m
    w = [n**a*m**b*(n-m)**c for a,b,c in exps]
    F = []
    for i, row in enumerate(edges):
        a,b,c = int(i == 0),0,0
        for j,d,e in row:
            t = w[e] if d % 2 else -w[e]
            f,g,h = F[j]
            a += t*f
            b += t*(f+g)
            c += t*(g+h+(f if d >= 2 else 0))
        F.append((a,b,c))
    for j,d,e in edges[-1]:
        f,g,_ = F[j]
        if d == 1:
            b -= w[e]*f
            c -= w[e]*g
        elif d == 2:
            c += w[e]*f
    B = b-5*a
    C = c-10*a-3*B
    assert a == (1+n)*(1+n+m)**4 - n*(1+n)**4
    return a,B,C

def delta(g):
    a,b,c = g
    return b*b-4*a*c

# Released blocks along a flag are disjoint, so the sum of their
# (size-1) exponents is at most 5. After n=km, the separate degrees
# in k,m are at most 5 for gamma, and 10 for its discriminant.
G = {(k,m):gamma(k,m) for k in range(2,13) for m in range(2,13)}
def newton(fun, deg):
    def diffs(v):
        out = []
        while v:
            out.append(v[0])
            v = [y-x for x,y in zip(v,v[1:])]
        return out
    R = [diffs([fun(G[k,m]) for m in range(2,deg+3)])
         for k in range(2,deg+3)]
    return list(zip(*(diffs(list(col)) for col in zip(*R))))

print("states, comparable type pairs:",len(states),sum(map(len,edges)))
for k,m in [(2,2),(3,2),(2,7),(12,2),(12,12)]:
    g = G[k,m]
    print("(n,m), gamma, discriminant:",(k*m,m),g,delta(g))

D = newton(delta,10)
for k,m in [(13,3),(3,14),(17,19)]:
    assert delta(gamma(k,m)) == sum(c*comb(k-2,i)*comb(m-2,j)
        for i,row in enumerate(D) for j,c in enumerate(row))
print("Newton coefficients of D in binom(k-2,i)*binom(m-2,j):",
      "constant",D[0][0],"minimum",min(map(min,D)),
      "negative",sum(c<0 for row in D for c in row),
      "positive",sum(c>0 for row in D for c in row))
good = []
for d in range(1,65):
    # Q = -d^2 gamma(-1/d); Q>0 separates the two negative roots.
    Q = newton(lambda g:d*g[1]-d*d*g[0]-g[2],5)
    if Q[0][0]>0 and min(map(min,Q))>=0:
        good.append(d)
print("certified separator denominators:",good)
if good:
    d = good[0]
    print("Newton rows for Q, d =",d)
    for row in newton(lambda g:d*g[1]-d*d*g[0]-g[2],5):
        print(*row)
```
