```python
from math import comb, gcd
from functools import cache
from random import Random
from collections import Counter
import sympy as sp

R = 24
Q = 1 << 320
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def unpack(z, d):
    a = []
    for _ in range(d + 1):
        u = z % Q
        if 2*u > Q:
            u -= Q
        a.append(u)
        z = (z-u)//Q
    assert z == 0
    return tuple(a)

# Gamma polynomial of 1+x+...+x^d, evaluated at the packing base Q.
def bracket(d):
    return sum((-Q)**i * C(d-i, i) for i in range(d//2+1))

V = [0] + [(-1)**(d+1)*bracket(d) for d in range(1, R+1)]
W = [0] + [(-1)**(d+1)*bracket(d-1) for d in range(1, R+1)]
# F* = A^{-1}, A_st=(-1)^d [d+1]_x. H*=F* Z(-x).
# A proper flat of corank d contributes F*_[0,F] times W[d] to H*.
B = [1]
for j in range(1, R+1):
    B.append(sum(C(j,i)*B[i]*V[j-i] for i in range(j)))

@cache
def full(k, h, b):
    # F* for U_{k,h} direct sum b coloops, from all its proper flats.
    s = k+b
    ans = sum(C(b,j)*full(k,h,j)*V[b-j] for j in range(b))
    for j in range(s):
        count = sum(C(h,a)*C(b,j-a)
                    for a in range(max(0,j-b), min(k-1,j)+1))
        ans += count*B[j]*V[s-j]
    return ans

def table(r, n):
    m = (r-1)//2
    u = sum(C(n,j)*B[j]*W[r-j] for j in range(r))
    D, budget = {}, {}
    for k in range(1,r):
        for h in range(k+1,n-r+k+1):
            o = n-h
            delta = sum(C(o,b)*full(k,h,b)*W[r-k-b] for b in range(r-k))
            for j in range(k,r):
                count = sum(C(h,a)*C(o,j-a)
                            for a in range(max(k,j-o),min(h,j)+1))
                delta -= count*B[j]*W[r-j]
            D[k,h] = unpack(delta,m)
            budget[k,h] = count  # affected (r-1)-subsets
    return unpack(u,m), D, budget

def value(p, a, b):
    # b^deg p(-a/b), exactly.
    v, bp = p[-1], 1
    for c in reversed(p[:-1]):
        bp *= b
        v = -a*v + c*bp
    return v

def probes(r):
    for e in range(-r-3, 5):
        for j in range(16,32):
            a, b = j << max(e,0), 16 << max(-e,0)
            g = gcd(a,b)
            yield a//g,b//g

def common(polys,r):
    m = (r-1)//2
    if not all(p[0]>0 and p[-1]>0 for p in polys):
        return None
    sep = []
    for a,b in probes(r):
        s = (-1)**(len(sep)+1)
        if all(s*value(p,a,b)>0 for p in polys):
            sep.append((a,b))
            if len(sep)==m-1:
                return sep
    return None

def exact_count(p):
    t = sp.Symbol("t")
    f = sp.Poly.from_list(list(reversed(p)),gens=t,domain=sp.ZZ).sqf_part()
    return f.degree(), int(f.count_roots(-sp.oo,0))

def explicit_check():
    n,r = 12,9
    blocks = [(sum(1<<j for j in H),k) for H,k in [
        (range(7),5), (range(5,12),6), ((0,1,2,3,7,8,9,10,11),8)]]
    E = (1<<n)-1
    rk = [min([r,S.bit_count()]+[k+(S&~H).bit_count() for H,k in blocks])
          for S in range(E+1)]
    flats = {}
    X = 1<<128
    for S in range(E,-1,-1):
        c = E^S
        if any(rk[S|(1<<i)]==rk[S] for i in range(n) if c>>i&1):
            continue
        v = (-X)**(r-rk[S])
        T = c
        while T:
            F = S|T
            if F in flats:
                d = rk[F]-rk[S]
                v -= (-1)**d*((X**(d+1)-1)//(X-1))*flats[F]
            T = (T-1)&c
        flats[S] = v
    u,D,_ = table(r,n)
    g = tuple(u[i]+sum(D[k,H.bit_count()][i] for H,k in blocks)
              for i in range(len(u)))
    assert flats[0] == sum(y*X**i*(1+X)**(r-1-2*i) for i,y in enumerate(g))
    print("independent individual-flat check:",len(flats),"flats; gamma",g,
          "square-free degree, negative root count",exact_count(g),flush=True)

known = {
    9:(-7,-3,-1),10:(-8,-4,-2),11:(-9,-5,-2,0),12:(-10,-5,-3,-1),
    13:(-11,-6,-3,-2,0),14:(-12,-6,-4,-2,0),15:(-13,-7,-4,-3,-1,1),
    16:(-14,-8,-5,-4,-2,0),17:(-15,-8,-5,-4,-2,-1,1),
    18:(-16,-9,-6,-4,-2,-1,0)}
def search(r,n,u,D):
    rng = Random(n*1009+r)
    E = (1<<n)-1
    sep = ([(1<<max(e,0),1<<max(-e,0)) for e in known[r]] if r in known
           else common([u],r))
    assert sep
    costs = [{typ:(-1)**(j+1)*value(p,a,b) for typ,p in D.items()}
             for j,(a,b) in enumerate(sep)]
    stats = Counter()
    def compatible(z,w):
        H,k=z; J,l=w
        return (H&J).bit_count() <= k+l-r
    def mask(items):
        return sum(1<<i for i in items)
    for trial in range(40):
        pivot = trial%len(sep)
        cost = costs[pivot]
        k = rng.randint(max(2,r//3),r-3)
        l = rng.randint(max(2,r-k),r-1)
        if l==k:
            l = r-1
        elems = rng.sample(range(n),n)
        h = rng.randint(k+1,min(k+4,n-l-1))
        j = rng.randint(l+1,min(l+4,n-h))
        blocks = [(mask(elems[:h]),k),(mask(elems[h:h+j]),l)]
        cand = []
        for attempt in range(160):
            k1 = rng.randint(max(2,r//3),r-1)
            h1 = rng.randint(k1+1,min(n-r+k1,k1+rng.choice((2,4,8,r))))
            z = mask(rng.sample(range(n),h1))
            step = rng.choice((1,2,n//2,n,n,n))
            orbit = sorted({((z<<i)|(z>>(n-i)))&E for i in range(0,n,step)})
            if any((v&w).bit_count()>2*k1-r for i,v in enumerate(orbit)
                   for w in orbit[:i]):
                continue
            cand.append((len(orbit)*cost[k1,h1],[(w,k1) for w in orbit]))
        cand.sort(key=lambda c:c[0])
        for _,group in cand:
            if all(compatible(z,w) for z in group for w in blocks):
                blocks.extend(group)
                stats["nontrivial_orbits"] += len(group)>1
        assert all(compatible(z,w) for i,z in enumerate(blocks) for w in blocks[:i])
        typ = Counter((k,H.bit_count()) for H,k in blocks)
        g = tuple(c+sum(mult*D[t][i] for t,mult in typ.items()) for i,c in enumerate(u))
        stats["mixed"] += 1
        stats["max_blocks"] = max(stats["max_blocks"],len(blocks))
        if not (g[0]>0 and g[-1]>0 and
                all((-1)**(i+1)*value(g,a,b)>0 for i,(a,b) in enumerate(sep))):
            stats["Sturm"] += 1
            d,z = exact_count(g)
            if d!=z:
                print("CANDIDATE",n,r,[(hex(H),k) for H,k in blocks],
                      "gamma",g,"square-free degree/count",d,z,flush=True)
                return stats,True
    return stats,False

explicit_check()
for r in range(9,25):
    row = []
    for n in (r+3,2*r,4*r):
        u,D,budget = table(r,n)
        tot = C(n,r-1)
        # Disjoint affected (r-1)-subsets imply sum_i budget_i <= tot.
        # Thus a common separator for U and these simplex vertices
        # certifies EVERY compatible packing at this (r,n).
        vertices = [u]+[tuple(budget[t]*v+tot*w for v,w in zip(u,p))
                        for t,p in D.items()]
        cert = common(vertices,r)
        row.append((n,len(D),cert if cert else "no common grid certificate"))
        if n==2*r:
            stats,failed = search(r,n,u,D)
            if failed:
                raise SystemExit
    print("rank",r,"(n,types,all-packing separators)",row,
          "actual mixed packing search",dict(stats),flush=True)
```
