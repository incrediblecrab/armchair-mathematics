```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

B = 1 << 112

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((j,) + s for j in range(min(n, cap), 0, -1)
                 for s in parts(n-j, j))

def dominated(x, y):
    return all(sum(x[:i]) <= sum(y[:i]) for i in range(1, len(x)+1))

@cache
def strip(lam, k):
    return tuple(nu for nu in parts(sum(lam)-k, lam[0])
                 if all(lam[i] >= (nu[i] if i < len(nu) else 0)
                        >= (lam[i+1] if i+1 < len(lam) else 0)
                        for i in range(len(lam))) and len(nu) <= len(lam))

@cache
def kostka(lam, content):
    if not content:
        return int(not lam)
    if not dominated(content, lam):
        return 0
    return sum(kostka(nu, content[:-1]) for nu in strip(lam, content[-1]))

def graph_schur(n, E, order):
    # Choose one independent set per color, in order of increasing color.
    # Row cliques bound the total occurrences of any k colors by sum(rho[:k]).
    left = [sum(1 << x for x,y in E if y == j) for j in range(n)]
    opts = defaultdict(list)
    for k in range(2, order[0][0]+1):
        for v in combinations(range(n), k):
            mask = sum(1 << x for x in v)
            if all(not mask & left[x] for x in v):
                opts[k].append((mask, tuple(left[x] for x in v)))
    @cache
    def worker(content):
        if not content:
            return lambda R: 1
        tail = worker(content[1:])
        k = content[0]
        if k == 1:
            @cache
            def walk(R):
                z, res = R, 0
                while z:
                    b = z & -z
                    z ^= b
                    inv = (left[b.bit_length()-1] & R).bit_count()
                    res += tail(R ^ b) << (112*inv)
                return res
        else:
            @cache
            def walk(R):
                res = 0
                for m, nbr in opts[k]:
                    if (m & R) == m:
                        f = tail(R ^ m)
                        if f:
                            res += f << (112*sum((z & R).bit_count() for z in nbr))
                return res
        return walk
    full = (1 << n)-1
    s = {}
    for lam in order:
        assert kostka(lam, lam) == 1
        s[lam] = worker(lam)(full) - sum(f * kostka(nu,lam) for nu,f in s.items())
    for lam in {x[i:] for x in order for i in range(len(x))}:
        worker(lam).cache_clear()
    worker.cache_clear()
    return s

def skew(lam):
    def rec(i, prev, k, h, v, size):
        if i == len(lam):
            yield tuple(z for z in k if z), h, v, size-h-v
            return
        ov = max(0, lam[i]-prev)
        if ov <= 1:
            for a in range(min(prev, lam[i])+1):
                z = lam[i]-a
                yield from rec(i+1, a, k+(a,), h+max(0,z-1), v+ov, size+z)
    return rec(0, lam[0], (), 0, 0, 0)

def digits(z, m):
    assert z >= 0
    out = []
    for _ in range(m+1):
        z,d = divmod(z,B)
        out.append(d)
    assert not z
    return out

for r in (3,4):
    rho = tuple(sorted((*range(1,r+1),2,r), reverse=True))
    n = sum(rho)
    L = [sum(z >= i for z in rho) for i in range(1,r+1)]
    cells = [(i,j) for i in reversed(range(r)) for j in range(L[i])]
    ix = {u:a for a,u in enumerate(cells)}
    G = set()
    for a,(i,j) in enumerate(cells):
        G.update((a,ix[i,k]) for k in range(j+1,L[i]))
        if i:
            G.update((a,ix[i-1,k]) for k in range(j))
            if L[i]-1-j == sum(w>j for w in L[i+1:]):
                G.add((a,ix[i-1,j]))
    a,b,c = ix[1,0],ix[1,1],ix[0,0]
    H,K = G-{(b,c)}, G|{(a,c)}
    D = len(H)
    A = sum(comb(z,2) for z in rho)
    assert D == A + sum(i*z for i,z in enumerate(rho))
    order = [x for x in parts(n,n) if dominated(x,rho)]
    h,g,k = [graph_schur(n,E,order) for E in (H,G,K)]
    def eps(x):
        return 1+(1-B)*sum((B**z-1)*B**i for i,z in enumerate(x))
    er = eps(rho)
    acc = defaultdict(int)
    hist = Counter()
    largest = (0,None)
    mass = 0
    for lam in order:
        hp,gp,kp = [digits(f,m) for f,m in
                    ((h[lam],D),(g[lam],D+1),(k[lam],D+2))]
        assert max(hp+gp+kp) <= factorial(n) < B//2
        get = lambda p,j: p[j] if 0 <= j < len(p) else 0
        norm = []
        for d in range(-1,D+2):
            pos = get(gp,D-d)+get(gp,D+1-d)
            neg = get(kp,D+1-d)
            f = pos-neg
            assert f == get(hp,D-d)
            if f:
                hist["positive"] += 1
                norm.append(d)
            elif neg:
                hist["exact cancellations"] += 1
                if neg > largest[0]:
                    largest = (neg,(lam,d))
        if norm:
            hist["surviving shapes"] += 1
            hist["gapless"] += int(norm == list(range(norm[0],norm[-1]+1)))
            hist["unit endpoints"] += int(all(hp[D-j] == 1 for j in (norm[0],norm[-1])))
        assert hp == hp[::-1]
        mass = max(mass,sum(hp))
        specs = list(skew(lam))
        if lam == rho:
            bs = [1+sum(y>j for y in lam[i+1:])-(z-1-j)
                  for i,z in enumerate(lam) for j in range(z)]
            assert h[lam] == B**A * prod((B**u-1)//(B-1) for u in bs)
            print("r",r,"top (q-integer,multiplicity)",sorted(Counter(bs).items()),flush=True)
        else:
            rhs = sum(acc[z]*(-B)**v*(1-B)**cc for z,hh,v,cc in specs)
            assert (er-eps(lam))*h[lam] == rhs
        for z,hh,v,cc in specs:
            acc[z] += h[lam]*B**hh*(-1)**v*(B-1)**cc
    assert mass*(8*n + len(order)*sum(len(parts(j,j)) for j in range(n+1))*4**n) < B
    print("r",r,"all shapes",len(parts(n,n)),"clique-dominated",len(order),
          "graph-vs-packed residuals all zero",dict(hist),
          "largest canceled coefficient (value,(shape,original degree))",largest,
          flush=True)
```
