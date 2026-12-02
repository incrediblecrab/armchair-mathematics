```python
from functools import cache
from itertools import combinations
from math import comb, gcd
from hashlib import sha256
from collections import Counter
import sympy as sp

N = 40

def rank(a, b):
    return min(3, min(a, 2) + b)

def cyclic(a, b):
    r = rank(a, b)
    return (not a or rank(a-1, b) == r) and (not b or rank(a, b-1) == r)

@cache
def H(a, b):
    # The dual of the restriction to a distinguished-line points and b outsiders.
    # A noncyclic ground set has coloops, which become loops in the dual.
    if a and rank(a-1, b) < rank(a, b):
        return H(a-1, b)
    if b and rank(a, b-1) < rank(a, b):
        return H(a, b-1)
    if a+b == 0:
        return (1,)
    q = a+b-rank(a, b)
    out = [0]*q + [(-1)**q]
    # Props. 4.6-4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
    # A dual upper flat corresponds to a cyclic subset of the primal.
    for i in range(a+1):
        for j in range(b+1):
            if (i, j) == (a, b) or not cyclic(i, j):
                continue
            d = q-(i+j-rank(i, j))
            assert d > 0
            m = comb(a, i)*comb(b, j)
            for e, v in enumerate(step(i, j, d)):
                out[e] += m*v
    assert out.pop() == 0 and out == out[::-1] and out[0] > 0
    return tuple(out)

@cache
def step(i, j, d):
    p = H(i, j)
    # Multiply by -(-1)^d (1+x+...+x^d).
    s, result = 0, []
    for t in range(len(p)+d):
        if t < len(p):
            s += p[t]
        if t > d:
            s -= p[t-d-1]
        result.append(s if d % 2 else -s)
    return tuple(result)

def gamma(p):
    L = len(p)-1
    v, g = list(p), []
    for j in range(L//2+1):
        c = v[j]
        g.append(c)
        for t in range(L-2*j+1):
            v[j+t] -= c*comb(L-2*j, t)
    assert not any(v)
    return tuple(g)

G = {(n,k): gamma(H(k, n-k)) for n in range(10,N+1)
     for k in (0, *range(3,n))}

@cache
def euler(m):
    if not m:
        return (1,)
    v = euler(m-1)
    return tuple((j+1)*(v[j] if j<len(v) else 0)
                 + (m-j)*(v[j-1] if j else 0) for j in range(m))

for n in range(10,N+1):
    r = n-3
    u = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        c = comb(n,j)*comb(n-j-1,r-j-1)
        for i,v in enumerate(euler(j)):
            for s in range(1,r-j):
                u[i+s] += c*v
    assert tuple(u) == H(0,n)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return p
    g = gcd(*p)
    return [v//g for v in p] if g>1 else p

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    zero, neg = [], []
    while a:
        zero.append((a[0]>0)-(a[0]<0))
        neg.append((1 if a[-1]>0 else -1)*(-1)**(len(a)-1))
        if not b:
            break
        r = a[:]
        while len(r)>=len(b):
            d = len(r)-len(b)
            c,t = abs(b[-1]), r[-1]*(1 if b[-1]>0 else -1)
            h = gcd(c,t)
            c,t = c//h,t//h
            r = [c*v for v in r]
            for i,v in enumerate(b):
                r[d+i] -= t*v
            r = primitive(r)
        a,b = b,[-v for v in r]
    count = variations(neg)-variations(zero)
    if len(a)>1:  # Sturm counts distinct roots; account for multiplicities.
        x = sp.Symbol("x")
        fac = sp.Poly.from_list(list(g[::-1]),x).sqf_list()[1]
        return sum(m*sturm(tuple(map(int,p.all_coeffs()[::-1]))) for p,m in fac)
    return count

def round_robin(n,k):
    pool = list(range(k,n))
    if len(pool)%2:
        pool.append(-1)
    blocks = [tuple(range(k))]
    for a in range(min(k,len(pool)-1)):
        for t in range(len(pool)//2):
            u,v = pool[t],pool[-1-t]
            if min(u,v)>=0:
                blocks.append((a,u,v))
        pool = [pool[0],pool[-1],*pool[1:-1]]
    return blocks

def mixed(n,blocks):
    pairs = [p for B in blocks for p in combinations(sorted(B),2)]
    assert len(set(pairs)) == len(pairs) and all(0<=v<n for B in blocks for v in B)
    h = Counter(map(len,blocks))
    base = G[n,0]
    return tuple(b + sum(m*(G[n,k][j]-b) for k,m in h.items())
                 for j,b in enumerate(base))

payload = "\n".join(f"{n}:{k}:"+",".join(map(str,g)) for (n,k),g in sorted(G.items()))
print("Single-line table: rows, SHA256, n=10 rows:",
      len(G), sha256(payload.encode()).hexdigest(),
      {k:v for (n,k),v in G.items() if n==10}, flush=True)

tested = Counter()
for n in range(10,N+1):
    for k in range(4,n-1):
        blocks = round_robin(n,k)
        g = mixed(n,blocks)
        expected = len(g)-1
        assert g[0]>0 and g[-1]>0
        count = sturm(g)
        tested[expected] += 1
        if n==10 and k==4:
            print("Example: n, blocks, Gamma, negative Sturm count:",n,blocks,g,count,flush=True)
        if count != expected:
            print("CANDIDATE:", n, blocks, g, count, expected, flush=True)
            raise SystemExit
print("Round-robin packings passing exact negative Sturm counts, by Gamma degree:",
      sorted(tested.items()), "total",sum(tested.values()))
```
