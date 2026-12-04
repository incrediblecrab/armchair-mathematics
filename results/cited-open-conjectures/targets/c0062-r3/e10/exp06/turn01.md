```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb

@cache
def children(lam):
    return tuple(tuple(x for x in a if x) for a in product(
        *(range(y, x + 1) for x, y in zip(lam, lam[1:] + (0,)))))

@cache
def Q(lam):
    return sum(x * (x - 1) // 2 for x in lam)

@cache
def edge(lam, eta):
    # c_lam psi_{lam/eta}/c_eta, encoded as powers of (1-q^a t^l).
    changed_rows = {i for i, x in enumerate(lam)
                    if i >= len(eta) or x != eta[i]}
    changed_cols = {j for i in changed_rows for j in
                    range((eta[i] if i < len(eta) else 0) + 1, lam[i] + 1)}
    z = Counter()
    for shape, sign in ((lam, 1), (eta, -1)):
        for i, x in enumerate(shape):
            for j in range(1, x + 1):
                leg = sum(y >= j for y in shape[i+1:])
                prime = i in changed_rows and j not in changed_cols
                z[x-j+int(prime), leg+int(not prime)] += sign
    return tuple(sorted((a,l,c) for (a,l),c in z.items() if c))

def paths(lam, p, s):
    n = sum(lam)
    for eta in children(lam):
        H = n - sum(eta) - p
        if H < 0:
            continue
        for nu in children(eta):
            L = max(0, s - sum(eta) + sum(nu))
            if L <= H:
                yield eta, nu, H, L

def addshift(dst, src, shift, sign):
    for h, val in src.items():
        d = h + shift
        dst[d] = dst.get(d, 0) + sign * val
        if not dst[d]:
            del dst[d]

def times_binom(poly, h):
    assert h > 0
    out = poly.copy()
    addshift(out, poly, h, -1)
    return out

def raw_layers(lam, paths0, b, qmin, qmax):
    out = [{} for _ in range(qmax - qmin + 1)]
    for eta, nu, H, L in paths0:
        q0 = Q(nu)
        if q0 > qmax:
            continue
        r = qmax - q0
        layers = [{0: 1}] + [{} for _ in range(r)]
        factors = Counter()
        for E in (edge(lam, eta), edge(eta, nu)):
            for a,l,c in E:
                if a <= r:
                    factors[a,l] += c
        for (a,l), c in factors.items():
            if a == 0:
                assert c >= 0
                for _ in range(c):
                    layers = [times_binom(poly, l) for poly in layers]
            else:
                for _ in range(abs(c)):
                    indices = range(r, a-1, -1) if c > 0 else range(a, r+1)
                    for i in indices:
                        addshift(layers[i], layers[i-a], l, -1 if c > 0 else 1)
        sign = (-1)**(b + sum(nu))
        for i, poly in enumerate(layers):
            addshift(out[q0-qmin+i], poly, H, sign)
            if L:
                addshift(out[q0-qmin+i], poly, L-1, -sign)
    return out

def first_three(lam, p, s):
    b = sum(lam)-p-s
    pp = list(paths(lam,p,s))
    lo = min(Q(nu) for _,nu,_,_ in pp)
    hi = lo + 2
    while True:
        z = raw_layers(lam,pp,b,lo,hi)
        idx = next((i for i,x in enumerate(z) if x), None)
        if idx is not None and idx+2 < len(z):
            return lo+idx, z[idx:idx+3], len(pp)
        hi = lo+idx+2 if idx is not None else hi+3
        assert hi <= Q(lam)+4

def normalized(poly, n, b, D):
    # Multiply by (t;t)_b/(1-t)^n exactly through degree D.
    a = [poly.get(i,0) for i in range(D+1)]
    for e in range(1,b+1):
        for i in range(D,e-1,-1):
            a[i] -= a[i-e]
    for _ in range(n):
        for i in range(1,D+1):
            a[i] += a[i-1]
    return a

zz = raw_layers((2,), list(paths((2,),1,1)), 0, 0, 3)
assert [normalized(z,2,0,5) for z in zz] == [
    [0]*6,[1,1,0,0,0,0],[0]*6,[0]*6]

def overlaps(lam,p,s,J,K):
    n = sum(lam)
    b = n-p-s
    v, raw, npaths = first_three(lam,p,s)
    f = [normalized(z,n,b,(max(J)+1)*K-1) for z in raw]
    totals = Counter()
    least = None
    strongest = None
    for k in range(2,K+1):
        for j in J:
            for h in range(k):
                terms = tuple(f[i][(j-i)*k+h] for i in range(j+1))
                val = sum(terms)
                d = (v+j)*k+h
                totals['tested'] += 1
                totals['zero'] += val == 0
                totals['negative'] += val < 0
                totals['mixed'] += min(terms) < 0 < max(terms)
                rec = (val,k,d,terms)
                if least is None or rec < least:
                    least = rec
                if min(terms)<0:
                    neg = -sum(min(x,0) for x in terms)
                    pos = sum(max(x,0) for x in terms)
                    if pos and (strongest is None or neg*strongest[1] > strongest[0]*pos):
                        strongest = (neg,pos,k,d,val,terms)
                if val < 0 and totals['negative'] == 1:
                    print("CANDIDATE",lam,(p,s)+(1,)*b,k,d,val,terms,flush=True)
    print("OVERLAP",lam,(p,s,b),"v",v,"paths",npaths,
          dict(totals),"minimum(value,k,d,terms)",least,
          "strongest(neg,pos,k,d,value,terms)",strongest,flush=True)
    return totals

total = Counter()
for m in range(6,13):
    total.update(overlaps((m,m,m-2),m-1,m-2,(1,2),3*m))
for m in range(6,9):
    lam = tuple(range(m,0,-1))
    for r in (2,3):
        total.update(overlaps(lam,m-r,r,(2,),4*m))
print("ALL OVERLAPS",dict(total))
for m in range(6,10):
    lam = tuple(range(m,0,-1))
    pp = list(paths(lam,m-3,m-3))
    print("FULL SCAN DIMENSIONS",m,len(pp),len({e for e,_,_,_ in pp}),
          min(Q(nu) for _,nu,_,_ in pp),max(Q(nu) for _,nu,_,_ in pp))
```
