```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

def newton(a, b, c):
    return (a, b-a, c-2*b+a)

def value(z, h):
    return z[0] + h*z[1] + h*(h-1)//2*z[2]  # t = 6+h

def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))

def negative_at(z):
    a, b, c = z
    if a < 0:
        return 0
    if c < 0 or (c == 0 and b < 0):
        h = 1
        while value(z, h) >= 0:
            h *= 2
        return h
    h = max(0, (-b+c-1)//c) if c else 0
    return h if value(z, h) < 0 else None

B = newton(*(2*t*t+9*t+11 for t in (6, 7, 8)))

def katona(k, extra):
    r = extra//2
    return 2**(extra%2) * sum(comb(k+2*r, a) for a in range(r+1))

products = [newton(*(katona(t,d)*katona(2*t,4-d) for t in (6,7,8)))
            for d in range(5)]
assert B in products and all(negative_at(sub(B,z)) is None for z in products)
print("n=3t+4; product deficits (D(6), delta D(6), delta^2 D), split extras 0..4:",
      [sub(B,z) for z in products], flush=True)

def experiment(i):
    j = 4-i
    def margins(x, y):
        r,s,E,G = x
        R,S,H,J = y
        c = (E&H).bit_count() + (G&J).bit_count()
        return (i-r-R+c, j-s-S+c)

    V = []
    for r in range(i+1):
        for s in range(j+1):
            if not 0 <= s-r <= 4-2*i:
                continue
            for E in range(1 << (2*i)):
                if E.bit_count() > r:
                    continue
                for G in range(1 << (2*j)):
                    if G.bit_count() > s:
                        continue
                    v = (r,s,E,G)
                    if min(margins(v,v)) >= 0:
                        V.append(v)

    n = len(V)
    adj = [0]*n
    for v in range(n):
        for u in range(v):
            if min(margins(V[u],V[v])) >= 0:
                adj[v] |= 1 << u
                adj[u] |= 1 << v
    assert V[0] == (0,0,0,0) and adj[0].bit_count() == n-1
    print("i, vertices, edges:", i, n, sum(a.bit_count() for a in adj)//2, flush=True)

    bulk = [(r-E.bit_count(),s-G.bit_count()) for r,s,E,G in V]
    assert all(a+b <= 2 for a,b in bulk)
    kinds = sorted(set(bulk))
    width = n.bit_length()
    units = [1 << (width*kinds.index(k)) for k in bulk]
    freq, representative = Counter(), {}

    def visit(P, X, sig, clique):
        if not P:
            if not X:
                freq[sig] += 1
                representative.setdefault(sig,clique)
            return
        pool = P|X
        score = -1
        while pool:
            bit = pool & -pool
            pool ^= bit
            u = bit.bit_length()-1
            d = (P & adj[u]).bit_count()
            if d > score:
                pivot,score = u,d
                if d == P.bit_count():
                    return
        choices = P & ~adj[pivot]
        while choices:
            bit = choices & -choices
            choices ^= bit
            u = bit.bit_length()-1
            visit(P & adj[u], X & adj[u], sig+units[u], clique|bit)
            P ^= bit
            X |= bit

    visit((1<<n)-1,0,0,0)
    print("maximal cliques, distinct bulk signatures:",sum(freq.values()),len(freq),flush=True)

    for A,C in ((1,2),(2,1)):
        weights = [newton(*(comb(A*t-i,a)*comb(C*t-j,b) for t in (6,7,8)))
                   for a,b in kinds]
        polys, reps = Counter(), {}
        for sig,mult in freq.items():
            counts = [(sig >> (width*k)) & ((1<<width)-1) for k in range(len(kinds))]
            z = tuple(sum(m*w[k] for m,w in zip(counts,weights)) for k in range(3))
            polys[z] += mult
            reps.setdefault(z,representative[sig])

        deficits = [sub(B,z) for z in polys]
        print("i,p/t,q/t:",i,A,C,"distinct weights:",len(polys),
              "componentwise minimum deficit:",tuple(map(min,zip(*deficits))),flush=True)
        for z in polys:
            h = negative_at(sub(B,z))
            if h is not None:
                t = 6+h
                vs = [v for k,v in enumerate(V) if reps[z] & (1<<k)]
                print("WIN at t =",t,"count",value(z,h),"benchmark",value(B,h),
                      "types (r,s,E-mask,G-mask):",vs,flush=True)
                print("upper triangular pair margins (intersection, common omissions):",
                      [margins(v,w) for v,w in combinations_with_replacement(vs,2)],flush=True)
                break

        eventual = max(polys,key=lambda z:z[::-1])
        differences = [sub(eventual,z) for z in polys if z != eventual]
        H = 0
        while not all(value(d,H)>0 and d[1]+H*d[2]>=0 for d in differences):
            H = 2*H+1
        runs = []
        for h in range(H+1):
            best = max(value(z,h) for z in polys)
            winners = tuple(sorted((sub(B,z),polys[z]) for z in polys if value(z,h)==best))
            if not runs or runs[-1][1] != winners:
                runs.append((6+h,winners))
        print("envelope: (first t, winning deficit polynomials and clique multiplicities);"
              " final run extends to infinity:",runs,flush=True)

for i in (1,2):
    experiment(i)
```
