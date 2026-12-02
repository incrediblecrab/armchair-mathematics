```python
from math import comb, gcd
from operator import sub
from functools import lru_cache
from time import monotonic
from sympy import primerange

# Prove entire field-size tails by exact alternating signs, rather than
# interpolating a high-degree discriminant. V_i(q) = q^i gamma_i(q).
def vectors(r, q):
    G, P = [[1]], [[1]]
    S = [[(-1)**i * comb(j-i, i) for i in range(j//2+1)] for j in range(r+1)]
    powers = [q**i for i in range(r+1)]
    for n in range(1, r+1):
        a = G[-1]+[0]
        G.append([powers[j]*a[j]+(a[j-1] if j else 0) for j in range(n+1)])
        d = (n-1)//2
        T = []
        for j in range(1, n):
            v = [0]*(d+1)
            for i,c in enumerate(S[j]):
                w = (-1)**(j+1)*c
                for h,y in enumerate(P[n-j]):
                    v[i+h] += w*y
            T.append(v)
        T.append([(-1)**(n+1)*c for c in S[n-1]])
        full = [sum(G[n][j]*T[j-1][i] for j in range(1,n+1))
                for i in range(d+1)]
        P.append(full)
    L = [[sum(G[s][j]*T[j-1][i] for j in range(1,s+1))
          for i in range(d+1)] for s in range(1,r)]
    gs = [[a-v for a,v in zip(full,loss)] for loss in L]
    gs.append([a-(q-1)*v+(q-2)*w for a,v,w in zip(full,L[-1],L[-2])])
    return [[v*powers[i] for i,v in enumerate(g)] for g in gs]

@lru_cache(maxsize=16384)
def weights(d, N, l):
    return tuple((l-N)**i*l**(d-i) for i in range(d+1))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def signed_values(v, cert):
    N, ls = cert
    d = len(v)-1
    return [(-1)**(d-i)*dot(v,weights(d,N,l)) for i,l in enumerate(ls)]

def passes(v,cert):
    return cert is not None and min(signed_values(v,cert)) > 0

def mesh(vs):
    vs = [[a//h for a in v] for v in vs for h in [gcd(*v)]]
    d = len(vs[0])-1
    for N in (256,1024,4096,16384,65536):
        runs, prev = [], 0
        for l in range(N+1):
            w = weights(d,N,l)
            a = dot(vs[0],w)
            s = (a>0)-(a<0)
            if s and all(s*dot(v,w)>0 for v in vs[1:]):
                if s != prev:
                    runs.append([])
                    prev = s
                runs[-1].append(l)
        if len(runs)==d+1:
            c = N,tuple([0]+[v[len(v)//2] for v in runs[1:-1]]+[N])
            assert all(passes(v,c) for v in vs)
            return c
    return None

def newton_positive(values):
    # f(Q+t) = sum_i Delta^i f(Q) binom(t,i); t is a nonnegative integer.
    if values[0] <= 0:
        return False
    while values:
        if values[0] < 0:
            return False
        if not any(values):
            break
        values = list(map(sub, values[1:], values))
    return True

start = monotonic()
Q = 256
small = set()
for p in primerange(Q):
    n = int(p)
    while n < Q:
        small.add(n)
        n *= int(p)
assert vectors(5,2)[2] == [630, 2*2938, 4*858]

for r in range(12,25):
    d = (r-1)//2
    # Degree bound: G(n,j) has degree j(n-j); the full rank n-j
    # contribution has degree <= C(n-j,2). Their sum of degrees is
    # <= C(n,2). Multiplying G(n-1,j) by q still respects that bound
    # since j>=1. The factor q^i in V_i costs at most d more.
    D = comb(r,2)+d
    a, b = vectors(r,Q), vectors(r,65536)
    c = mesh([a[-2],a[-1],b[-2],b[-1]])
    if c is None:
        print("r",r,"no common tail pencil mesh found",flush=True)
        continue
    cs = [c if passes(v,c) and passes(w,c) else mesh([v,w])
          for v,w in zip(a,b)]
    assert cs[-2] == cs[-1] == c
    if None in cs:
        print("r",r,"individual tail mesh missing",flush=True)
        continue
    cols = [[[] for _ in range(d+1)] for _ in cs]
    for j in range(D+2):
        vs = a if j == 0 else vectors(r,Q+j)
        for block,v,cert in zip(cols,vs,cs):
            for col,val in zip(block,signed_values(v,cert)):
                col.append(val)
    bad = []
    for s,block in enumerate(cols,1):
        for i,col in enumerate(block):
            # Independent degree-bound consistency check.
            assert sum((-1)**j*comb(D+1,j)*z for j,z in enumerate(col)) == 0
            if not newton_positive(col[:-1]):
                bad.append((s,i))
    if bad:
        print("r",r,"tail sign not certified",bad[:8],flush=True)
        continue

    prev, own = None, [None]*(r-1)
    for q in sorted(small):
        vs = vectors(r,q)
        endpoints = vs[-2:]
        cert = next((h for h in (c,prev) if all(passes(v,h) for v in endpoints)),None)
        if cert is None:
            cert = mesh(endpoints)
        assert cert is not None, (r,q,"pencil")
        prev = cert
        for s,v in enumerate(vs[:-1]):
            if any(passes(v,h) for h in (cert,cs[s],own[s])):
                continue
            own[s] = mesh([v])
            assert own[s] is not None, (r,q,s+1)

    print("r",r,"ALL field sizes certified; finite field sizes below",Q,":",len(small),
          "; tail sign polynomials",r*(d+1),"; degree bound",D,
          "; distinct tail meshes",len(set(cs)),"; pencil mesh",c,
          "; seconds",int(monotonic()-start),flush=True)
    if monotonic()-start>215:
        break
```
