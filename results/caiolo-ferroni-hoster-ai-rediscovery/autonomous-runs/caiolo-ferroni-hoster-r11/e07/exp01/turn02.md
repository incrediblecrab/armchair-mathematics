```python
from itertools import product
from functools import lru_cache
from operator import mul
from fractions import Fraction
from math import comb, gcd
from collections import Counter
from time import monotonic

A,B,C,D = 3,12,48,192
CH = {A|B,A|C,A|D,B|C,B|D}
layouts = [("Fano",7,7,25), ("Vamos AB/AC",8,A|B,A|C),
           ("Vamos AC/AD",8,A|C,A|D), ("Vamos AC/BC",8,A|C,B|C)]
BITS = 192
X = 1 << BITS

def rank(n,S):
    j = S.bit_count()
    if n == 8:
        return 3 if S in CH else min(4,j)
    if j != 3:
        return min(3,j)
    v = 0
    for i in range(7):
        if S >> i & 1:
            v ^= i+1
    return 2 if not v else 3

def prepare(layout,r):
    name,n,L,M = layout
    E = (1<<n)-1
    s,k = rank(n,E),r-rank(n,E)
    F = sorted((S for S in range(E+1) if all(
        rank(n,S|1<<i)>rank(n,S) for i in range(n) if not S>>i&1
    )), key=lambda S:(rank(n,S),S))
    assert len(F) == (16 if n==7 else 79)
    I = range(len(F))
    q = [rank(n,S) for S in F]
    lev = [k+i for i in q]
    low = [[t for t in I if F[t]&G==F[t]] for G in F]
    regions = (L&M,L&~M,M&~L,E&~(L|M))
    types = [tuple((S&v).bit_count() for v in regions) for S in F]
    shapes = sorted(set(types))
    typ = [shapes.index(w) for w in types]
    mu,cm = [],[]
    for f in I:
        row = {f:1}
        for g in low[f][:-1]:
            for t,v in mu[g].items():
                row[t] = row.get(t,0)-v
        mu.append(row)
        z = Counter()
        for t,v in row.items():
            z[typ[t]] += v
        cm.append([(u,v) for u,v in z.items() if v])

    K = [(-1)**i*((X**(i+1)-1)//(X-1)) for i in range(r+1)]
    Z = [(-X)**i for i in range(r+1)]
    vb = [1]
    for j in range(1,r):
        vb.append(-sum(comb(j,i)*vb[i]*K[j-i] for i in range(j)))

    # The old flats form an upper ideal. For an old G, all upper
    # intervals are unchanged, so h[G]=(K_old^-1 B)[G,top].
    h = [0]*len(F)
    for f in reversed(I):
        h[f] = Z[s-q[f]]-sum(K[q[g]-q[f]]*h[g] for g in I
                               if g>f and F[g]&F[f]==F[f])

    # In the bottom-row inversion, eliminate the old block symbolically.
    # H = sum_boolean S vb[j] B[r-j]
    #     - sum_old G h[G] sum_boolean S<=G vb[j] K[lev[G]-j].
    # Each row below is expressed in binom(N_T,j) by closure inversion.
    def accumulate(indices,w):
        row = Counter()
        for f in indices:
            for t,v in cm[f]:
                for j in range(lev[f]):
                    row[t*r+j] += v*w[j]
        return {i:v for i,v in row.items() if v}

    initial = accumulate(I,[vb[j]*Z[r-j] for j in range(r)])
    patches = []
    for g in I:
        patches.append(accumulate(low[g],[-h[g]*vb[j]*K[lev[g]-j]
                                          for j in range(lev[g])]))

    @lru_cache(256)
    def weights(active):
        row = Counter(initial)
        for g in active:
            row.update(patches[g])
        result = []
        for t in range(len(shapes)):
            w = tuple(row[t*r+j] for j in range(r))
            if any(w):
                result.append((t,w))
        return result

    @lru_cache(None)
    def chamber(a,b,c):
        return tuple(f for f,(i,j,l,o) in enumerate(types)
                     if i*a+j*b+l*c+o >= lev[f])

    @lru_cache(None)
    def bins(N):
        return tuple(comb(N,j) for j in range(r))

    def packed(a,b,c):
        N = [i*a+j*b+l*c+o for i,j,l,o in shapes]
        if N[typ[-1]] < r:
            return None
        # The extra r bits also accommodate the mixed differences below.
        assert 2*r+r*N[typ[-1]].bit_length() < BITS-1
        active = chamber(min(a,k+1),min(b,k+1),min(c,k+1))
        assert active[-1]==len(F)-1
        return sum(sum(map(mul,bins(N[t]),w)) for t,w in weights(active))

    i,j = F.index(L),F.index(M)
    def oldcount(a,b,c):
        J = chamber(min(a,k+1),min(b,k+1),min(c,k+1))
        return int(i in J)+int(j in J)
    return packed,oldcount,k

def gamma(H,r):
    p = []
    for _ in range(r):
        t = (H+X//2)%X-X//2
        p.append(t)
        H = (H-t)//X
    assert H==0 and p==p[::-1]
    g = []
    for j in range((r+1)//2):
        g.append(p[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    d = gcd(*p)
    return [v//d for v in p] if d else []

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*g[i] for i in range(1,len(g))])
    seq = [a,b]
    while len(b)>1:
        t = a[:]
        u = abs(b[-1])
        s = 1 if b[-1]>0 else -1
        while len(t)>=len(b):
            shift,v = len(t)-len(b),s*t[-1]
            t = [u*q for q in t]
            for j,q in enumerate(b):
                t[shift+j] -= v*q
            t = primitive(t)
        if not t:
            break
        a,b = b,[-q for q in t]
        seq.append(b)
    def var(vals):
        v = [q>0 for q in vals if q]
        return sum(i!=j for i,j in zip(v,v[1:]))
    return (var([p[-1]*(-1)**(len(p)-1) for p in seq]),
            var([p[0] for p in seq]),len(seq[-1])-1)

def newton_boxes(packed,k,r):
    # At a parameter >=k+1, every base flat meeting its region is
    # already old. Hence on each box the old ideal is constant, and H
    # is a polynomial of total multiplicity degree <=r-1 (see rows).
    P = r-1
    for base in product(range(1,k+2),repeat=3):
        high = [i for i,b in enumerate(base) if b==k+1]
        if packed(*base) is None:
            assert not high
            continue
        vals = {}
        for u in product(range(P+1),repeat=len(high)):
            if sum(u)>P:
                continue
            t = list(base)
            for i,v in zip(high,u):
                t[i] += v
            vals[u] = packed(*t)
        for i in range(len(high)):
            for u in vals:
                if u[i]:
                    continue
                ids = [u[:i]+(j,)+u[i+1:] for j in range(P-sum(u)+1)]
                line = [vals[v] for v in ids]
                for v in ids:
                    vals[v] = line[0]
                    line = [b-a for a,b in zip(line,line[1:])]
        yield base,vals

grid = sorted({Fraction(i,2**p) for i in range(1,32,2) for p in range(23)}
              | {Fraction(i,j) for i in range(1,13) for j in range(1,18)})
def filter_signs(pool,g,strict):
    for z,(sg,w) in list(pool.items()):
        t = sg*sum(map(mul,g,w))
        if t<0 or (strict and t==0):
            del pool[z]

def separators(pool):
    runs = []
    for z,(sg,w) in sorted(pool.items()):
        if not runs or runs[-1][0]!=sg:
            runs.append((sg,[]))
        runs[-1][1].append(z)
    return [(sg,str(min(zs,key=lambda z:z.numerator+z.denominator))) for sg,zs in runs]

t0 = monotonic()
for r in (7,9,11,13):
    d = (r-1)//2
    finite = coeff = None
    for layout in layouts:
        packed,oldcount,k = prepare(layout,r)
        choices = sorted(set(range(1,k+2))|{2*k+1,97})
        stats,trans,seen = Counter(),Counter(),{}
        for abc in product(choices,repeat=3):
            H = packed(*abc)
            if H is None:
                continue
            if H not in seen:
                g = gamma(H,r)
                assert min(g)>0
                v = sturm(g)
                if v!=(d,0,0):
                    print("INVESTIGATE",layout,r,abc,g,v,flush=True)
                    raise SystemExit
                seen[H] = v
                if finite is None:
                    finite = {}
                    for z in grid:
                        w = tuple((-z.numerator)**i*z.denominator**(d-i)
                                  for i in range(d+1))
                        sg = sum(map(mul,g,w))
                        if sg:
                            finite[z] = (1 if sg>0 else -1,w)
                    coeff = finite.copy()
                filter_signs(finite,g,True)
            stats[seen[H]] += 1
            trans[oldcount(*abc)] += 1
        if r==7:
            if layout[1]==7:
                assert gamma(packed(1,1,1),r)==(1,114,720,272)
                assert gamma(packed(1,2,1),r)==(28,2563,13725,4529)
            sample = (2,2,1) if layout[1]==7 else (1,2,1)
            print("threshold sample",layout[0],sample,oldcount(*sample),
                  gamma(packed(*sample),r))
        print("finite",layout[0],r,dict(stats),"transitions",
              tuple(trans[i] for i in range(3)),"distinct",len(seen),flush=True)

        boxes = nz = total = 0
        ends = True
        unique = set()
        for base,vals in newton_boxes(packed,k,r):
            boxes += 1
            total += len(vals)
            for H in vals.values():
                if not H:
                    continue
                nz += 1
                if H in unique:
                    continue
                unique.add(H)
                g = gamma(H,r)
                ends &= (g[0]>=0 and g[-1]>=0)
                filter_signs(coeff,g,False)
        print("Newton",layout[0],r,"boxes,slots,nonzero,distinct",
              (boxes,total,nz,len(unique)),"weak endpoints",ends,flush=True)
    universal = {z:w for z,w in coeff.items() if z in finite}
    print("rank",r,"finite sign runs",separators(finite),
          "all-parameter coefficient sign runs",separators(universal),
          "seconds",round(monotonic()-t0,1),flush=True)
```
