```python
from math import comb, ceil, floor
from fractions import Fraction as Q
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.optimize import linprog

def gamma(h):
    h = list(h)
    d = len(h) - 1
    g = []
    for i in range(d // 2 + 1):
        g.append(h[i])
        for j in range(d - 2*i + 1):
            h[i+j] -= g[-1] * comb(d-2*i, j)
    assert not any(h)
    return tuple(g)

def single(n, k, s):
    # A dual flat is represented by its complement C, of type (a,b).
    def rank(a, b):
        return min(k, min(a, k-1) + b)
    h = {}
    for a in range(s+1):
        for b in range(n-s+1):
            u = rank(a,b)
            if (a and rank(a-1,b) != u) or (b and rank(a,b-1) != u):
                continue
            c = a+b-u
            p = [0]*c + [(-1)**c]
            for (i,j), (v,f) in h.items():
                if i > a or j > b:
                    continue
                d = c-v
                w = -(-1)**d * comb(a,i)*comb(b,j)
                for z, coeff in enumerate(f):
                    for e in range(d+1):
                        p[z+e] += w*coeff
            if c:
                assert p.pop() == 0 and p == p[::-1]
            h[a,b] = c,p
    g = gamma(h[s,n-s][1])
    assert g[0] == comb(n-1,k) - comb(s,k)
    return g

def plus(g,h):
    return tuple(a+b for a,b in zip(g,h))

def difference(g,h):
    return tuple(a-b for a,b in zip(g,h))

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def dataset(r,k):
    n = r+k
    base = single(n,k,0)
    one = {s:single(n,k,s) for s in range(k,n-1)}
    delta = {s:difference(g,base) for s,g in one.items()}
    groups = []
    for L,g in one.items():
        # Condition on one fixed largest block of size L.
        J = [j for j in range(1,k) if C(n-L,j)*C(L,k-1-j)]
        cap = [C(n-L,j)*C(L,k-1-j) for j in J]
        cols = []
        for t in range(k,min(L,n+k-2-L)+1):
            for i in range(max(0,t-(n-L)), min(t,k-2)+1):
                col = tuple(C(t-i,j)*C(i,k-1-j) for j in J)
                assert sum(col) == comb(t,k-1)
                cols.append((t,col))
        groups.append((L,g,cap,cols))
    return base,one,delta,groups

def signed(g,j,t):
    a,b = t
    m = len(g)-1
    return sum((-1)**(i+j)*v*a**i*b**(m-i) for i,v in enumerate(g))

def lower_bound(data,j,t):
    base,one,delta,groups = data
    ans = Q(signed(base,j,t))
    if ans <= 0:
        return None
    used_lp = 0
    loss = {s:-signed(d,j,t) for s,d in delta.items()}
    for L,g,cap,cols in groups:
        F = signed(g,j,t)
        if F <= 0:
            return None
        costs = [(loss[s],col) for s,col in cols if loss[s] > 0]
        if not costs:
            ans = min(ans,F)
            continue
        v = F - sum(cap)*max(Q(c,sum(col)) for c,col in costs)
        if v <= 0:
            # Dual packing prices. Floating point only proposes prices;
            # feasibility and the resulting lower bound are checked over Q.
            A = [[z/b for z,b in zip(col,cap)] for c,col in costs]
            res = linprog(np.ones(len(cap)), A_ub=-np.array(A),
                          b_ub=-np.array([c/F for c,col in costs]),
                          bounds=(0,None),method="highs")
            if not res.success or res.fun >= 1.000001:
                return None
            w = [Q(ceil(max(0.0,u)*10**10)+1,10**10) for u in res.x]
            scale = max(Q(c,F)/sum(p*Q(z,b) for p,z,b in zip(w,col,cap))
                        for c,col in costs)
            price = [F*scale*p/b for p,b in zip(w,cap)]
            assert all(sum(p*z for p,z in zip(price,col)) >= c for c,col in costs)
            v = F - sum(p*b for p,b in zip(price,cap))
            if v <= 0:
                return None
            used_lp += 1
        ans = min(ans,v)
    return ans,used_lp

z = sp.symbols("z")
def poly(g,neg=False):
    return sp.Poly.from_list([v*((-1)**i if neg else 1)
                              for i,v in reversed(list(enumerate(g)))],z)

def isolators(g):
    boxes = poly(g,True).intervals(eps=sp.Rational(1,10**8))
    if len(boxes) != len(g)-1 or any(a <= 0 or m != 1 for (a,b),m in boxes):
        print("CHECK SINGLE BLOCK",g,boxes,flush=True)
        raise SystemExit
    return [(Q(int(a.p),int(a.q)),Q(int(b.p),int(b.q))) for (a,b),m in boxes]

def separators(datas,boxes,r):
    m = (r-1)//2
    cert = []
    for j in range(m+1):
        if j in (0,m):
            pts = [(0,1)] if j == 0 else [(1,0)]
        else:
            lo = max(B[j-1][1] for B in boxes)
            hi = min(B[j][0] for B in boxes)
            if lo >= hi:
                return None
            pts = []
            seen = set()
            for b in range(1,513):
                a0,a1 = floor(lo*b)+1,ceil(hi*b)-1
                if a0 <= a1:
                    for a in ((a0+a1)//2,a0,a1):
                        q = Q(a,b)
                        if q not in seen:
                            pts.append((q.numerator,q.denominator))
                            seen.add(q)
                if len(pts) >= 48:
                    break
        for t in pts:
            vals = []
            for data in datas:
                v = lower_bound(data,j,t)
                if v is None:
                    break
                vals.append(v)
            else:
                lb = min(v[0] for v in vals)
                cert.append((t, floor(lb), sum(v[1] for v in vals)))
                break
        else:
            return None
    return cert

D = {}
for r in (7,9,11):
    ks = range(3,9)
    for k in ks:
        D[r,k] = dataset(r,k)
    box = {k:[isolators(g) for g in [D[r,k][0],*D[r,k][1].values()]] for k in ks}
    cert = separators([D[r,k] for k in ks],sum(box.values(),[]),r)
    print("r",r,"shared [(t as a/b; 1/0=infinity), exact floored lower bound, LP calls]:",
          cert,flush=True)
    if cert is None:
        for k in ks:
            print("  k",k,separators([D[r,k]],box[k],r),flush=True)

# Independent uncompressed check on a genuine mixed-size block system.
n,k = 10,3
blocks = [{0,1,2,3,4},{0,5,6,7},{1,5,8}]
mask = lambda u: sum(1<<i for i in u)
E = (1<<n)-1
basesM = [E^mask(B) for B in combinations(range(n),k)
          if not any(set(B) <= S for S in blocks)]
rank = [max((X&B).bit_count() for B in basesM) for X in range(E+1)]
flats = sorted((X for X in range(E+1) if all(rank[X|1<<i] > rank[X]
               for i in range(n) if not X>>i&1)),key=int.bit_count)
h = {0:[1]}
for G in flats[1:]:
    mu = {G:1}
    subs = [F for F in flats if F != G and F&G == F]
    for F in reversed(subs):
        mu[F] = -sum(v for Y,v in mu.items() if F&Y == F)
    d = rank[G]
    p = [(-1)**d*mu[0]] + [0]*(d-1)
    for F in subs:
        gap = d-rank[F]
        w = (-1)**gap*mu[F]
        for i,v in enumerate(h[F]):
            for j in range(1,gap):
                p[i+j] += w*v
    h[G] = p
g = gamma(h[E])
base,_,delta,_ = D[7,3]
predict = base
for S in blocks:
    predict = plus(predict,delta[len(S)])
assert predict == g
print("mixed test:",len(flats),"flats; H* ascending",h[E],"gamma",g,
      "cubic discriminant",poly(g).discriminant(),
      "Sturm negative roots",poly(g).count_roots(-sp.oo,0))
```
