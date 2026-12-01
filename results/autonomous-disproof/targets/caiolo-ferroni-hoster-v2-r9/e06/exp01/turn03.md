```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, gcd
from fractions import Fraction
from time import monotonic
import numpy as np

N = 5
start = monotonic()
parts = (0, 1, 2, 4, 7)
pairs = ((0, 1), (0, 2), (1, 2))
def join(a, b):
    c = a | b
    return 7 if c.bit_count() >= 2 else c
def tr(p):
    return 2 if p == 7 else int(bool(p))
def allows(o, p):
    return (o >> parts.index(p)) & 1

def core(k):
    V = 3+k
    ed = [(i,j) for j in range(3,V) for i in range(3)] + list(combinations(range(3,V),2))
    info, rows, mult, reps, lookup, oldnu = [], [], [], [], {}, []
    ids = [-1]*(1 << len(ed))
    for m in range(len(ids)):
        cc = list(range(V))
        bits = [i for i in range(len(ed)) if m >> i & 1]
        for i in bits:
            a,b = (cc[v] for v in ed[i])
            if a != b:
                cc = [a if x == b else x for x in cc]
        p = sum(1 << j for j,(a,b) in enumerate(pairs) if cc[a] == cc[b])
        u = len(bits)-V+len(set(cc))
        ns = [u+tr(p)+tr(h)-tr(join(p,h)) for h in parts]
        oldnu.append(ns)
        o = sum(1 << j for j in range(5)
                if all(oldnu[m^(1 << i)][j] == ns[j]-1 for i in bits))
        if not allows(o,7):
            continue
        hist = Counter()
        if m:
            d = (m-1)&m
            while True:
                if ids[d] >= 0:
                    hist[ids[d]] += 1
                if not d:
                    break
                d = (d-1)&m
        row = tuple(sorted(hist.items()))
        key = ns[-1],p,o,row
        if key not in lookup:
            lookup[key] = len(info)
            info.append(key[:3])
            rows.append(row)
            mult.append(0)
            reps.append([ed[i] for i in bits])
        ids[m] = lookup[key]
        mult[ids[m]] += 1
    return info,rows,mult,reps,ids[-1]

def extra(n):
    cc = [tuple(a.count(j) for j in range(1,5))
          for a in combinations_with_replacement(range(5),n)]
    idx = {c:i for i,c in enumerate(cc)}
    typ = (1,2,4,7)
    def part(c):
        p = 0
        for t,k in zip(typ,c):
            if k:
                p = join(p,t)
        return p
    info,rows = [],[]
    for i,c in enumerate(cc):
        leaves = [j for j,k in enumerate(c) for _ in range(k)]
        rest = {}
        for j in set(leaves):
            v = list(c)
            v[j] -= 1
            rest[j] = part(v)
        o = sum(1 << j for j,h in enumerate(parts)
                if all((join(h,rest[l]) & typ[l]) == typ[l] for l in rest))
        info.append((sum(c)+c[3],part(c),o))
        hist = Counter({(0,0,0,0):1})
        for l in leaves:
            out = hist.copy()
            for v,w in hist.items():
                for j in (range(4) if l == 3 else (l,)):
                    y = list(v)
                    y[j] += 1
                    out[tuple(y)] += w
            hist = out
        assert hist.pop(c) == 1
        row = tuple((idx[v],w) for v,w in hist.items())
        assert all(j < i for j,w in row)
        rows.append(row)
    return cc,idx,info,rows

def zeta(a,axis,rows):
    b = np.moveaxis(a,axis,0)
    for i in reversed(range(len(rows))):
        for j,w in rows[i]:
            if w == 1:
                b[i] += b[j]
            else:
                b[i] += w*b[j]

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    d = gcd(*a)
    return [v//d for v in a]

def variations(a):
    s = [v > 0 for v in a if v]
    return sum(u != v for u,v in zip(s,s[1:]))

def sturm(g):
    a = primitive(list(g))
    assert a and a[0] > 0
    d = len(a)-1
    if not d:
        return 0,0
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a,b]
    while True:
        c = a[:]
        while len(c) >= len(b):
            shift = len(c)-len(b)
            h = gcd(c[-1],b[-1])
            u = abs(b[-1])//h
            v = c[-1]//h * (1 if b[-1] > 0 else -1)
            c = [u*x for x in c]
            for i,y in enumerate(b):
                c[shift+i] -= v*y
            c = primitive(c)
        if not c:
            break
        a,b = b,[-x for x in c]
        chain.append(b)
    if len(b) > 1:
        from sympy import Poly, symbols
        sq = Poly.from_list(g[::-1],symbols('t')).sqf_part()
        coeff = tuple(map(int,reversed(sq.all_coeffs())))
        return sturm(coeff if coeff[0] > 0 else tuple(-v for v in coeff))
    return d,variations([p[-1]*(-1)**(len(p)-1) for p in chain])-variations([p[0] for p in chain])

A,B = core(2),core(3)
cc,idx,E,erows = extra(N)
shape = (len(E),len(A[0]),len(B[0]))
rk = np.full(shape,-1,dtype=np.int16)
templates = {}
for k,(qe,pe,oe) in enumerate(E):
    if (pe,oe) not in templates:
        t = np.full(shape[1:],-1000,dtype=np.int16)
        for i,(qa,pa,oa) in enumerate(A[0]):
            for j,(qb,pb,ob) in enumerate(B[0]):
                ab = join(pa,pb)
                if allows(oa,join(pb,pe)) and allows(ob,join(pa,pe)) and allows(oe,ab):
                    t[i,j] = qa+qb-tr(join(ab,pe))
        templates[pe,oe] = t
    t = templates[pe,oe]+qe
    rk[k] = np.where(t >= 0,t,-1)
R = 12+2*N
assert rk.max() == R and np.count_nonzero(rk == 0) == 1
ids = [np.flatnonzero(rk.ravel() == r) for r in range(R+1)]
bits = (factorial(19+3*N)//factorial(19+3*N-R)).bit_length()+1
T = 1 << bits
Q = [1,1]
for r in range(2,R+1):
    Q.append(Q[-1]-T*Q[-2])
H = np.zeros(shape,dtype=object)
hf = H.ravel()
for r in range(1,R+1):
    hf[ids[r]] = (-1)**(r+1)*Q[r-1]
for s in range(1,R):
    z = np.zeros(shape,dtype=object)
    z.ravel()[ids[s]] = hf[ids[s]]
    for axis,rows in ((1,A[1]),(2,B[1]),(0,erows)):
        zeta(z,axis,rows)
    zz = z.ravel()
    for r in range(s+1,R+1):
        hf[ids[r]] -= ((-1)**(r-s)*Q[r-s])*zz[ids[r]]
    del zz,z

def unpack(v,r):
    assert 0 < v < T**((r-1)//2+1)
    return tuple((v >> (bits*i)) & (T-1) for i in range((r-1)//2+1))

weight = np.outer(A[2],B[2])
tot = [[0]*(R+1) for _ in range(N+1)]
first = [[0]*(R+1) for _ in range(N+1)]
for k,c in enumerate(cc):
    byrank = np.bincount(rk[k].ravel()+1,weights=weight.ravel(),minlength=R+2)[1:].astype(np.int64)
    l = sum(c)
    for n in range(l,N+1):
        w = comb(n,l)*factorial(l)
        for q in c:
            w //= factorial(q)
        for r in range(R+1):
            tot[n][r] += w*int(byrank[r])
for n in range(N+1):
    k = idx[0,0,0,n]
    r = 12+2*n
    g = unpack(H[k,A[-1],B[-1]],r)
    assert tot[n][0] == 1
    print("n",n,"positive_labeled",sum(tot[n][1:]),"host_gamma",g,flush=True)

worst = None
miss = repeated = drops = 0
for r in range(1,R+1):
    seen = set()
    for k in sorted(range(len(cc)),key=lambda k:sum(cc[k])):
        mask = rk[k] == r
        new = set(H[k][mask])-seen
        seen.update(new)
        first[sum(cc[k])][r] += len(new)
        for v in new:
            g = unpack(v,r)
            assert g[0] > 0
            d = max(i for i,c in enumerate(g) if c)
            sd,neg = sturm(g)
            repeated += sd < d
            drops += d != len(g)-1
            if sd != neg:
                i,j = np.argwhere(mask & (H[k] == v))[0]
                ed = A[3][i]+[(u+2 if u>=3 else u,w+2 if w>=3 else w) for u,w in B[3][j]]
                leaves = [l for l,q in enumerate(cc[k]) for _ in range(q)]
                ed += [(t,8+a) for a,l in enumerate(leaves) for t in (range(3) if l==3 else pairs[l])]
                print("DEFICIT TO RECHECK",r,g,sd,neg,ed,flush=True)
                raise SystemExit
            hit = False
            for j in range(1,d):
                a,b = g[j]**2,g[j-1]*g[j+1]
                if not b:
                    continue
                hit |= a <= 4*b
                if worst is None or a*worst[1] < worst[0]*b:
                    worst = a,b,r,j,g,cc[k]
            miss += hit
for n in range(N+1):
    print("n",n,"distinct_rank_gamma",sum(sum(row) for row in first[:n+1]),
          "new_at_exactly_n",sum(first[n]),flush=True)
a,b,*details = worst
print("degree_drops",drops,"repeated",repeated,"not_strict_Kurtz",miss,
      "min_adjacent_ratio",Fraction(a,b),"rank,index,gamma,extra_counts",details,
      "seconds",round(monotonic()-start,2),flush=True)
```
