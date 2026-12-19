```python
from collections import Counter, defaultdict
from functools import reduce, cache
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm

import numpy as np
from scipy.optimize import linprog

def four(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1)
            for b in range(n-a+1) for c in range(n-a-b+1)]

def grid(t):
    return [a+b+c for j in range(t+1) for b in four(j)
            for a in four(t-j) for c in four(t-j)]

edges = [(i,j) for p,r in ((0,2),(0,4),(2,4))
         for i in (p,p+1) for j in (r,r+1)]
unit = [tuple(int(i==j) for i in range(12)) for j in range(12)]
free = (0,1,2,4,5,6,7,8,9,10)

def forms(y,S):
    x = [[0]*6 for _ in range(6)]
    for (i,j),v in zip(edges,y):
        x[i][j] = v
    out = []
    for h,k in enumerate((1,3,5)):
        x[k-1][k] = S[h]-sum(x[i][j] for i in range(k) for j in range(k,6))
        out.append([-x[k-1][k]])
    for i in range(5):
        out.append([sum(x[k][i+1] for k in range(h+1))-sum(x[k][i] for k in range(h))
                    for h in range(i+1)])
        out.append([sum(x[i][j:])-sum(x[i+1][j+1:]) for j in range(i+1,6)])
    return out

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def rank101(rows):
    piv = {}
    for w in rows:
        a = [v%101 for v in w]
        for j in range(len(a)):
            if not a[j]:
                continue
            if j not in piv:
                inv = pow(a[j],-1,101)
                piv[j] = [(v*inv)%101 for v in a]
                break
            c = a[j]
            a = [(v-c*u)%101 for v,u in zip(a,piv[j])]
    return len(piv)

def merge(table,key,h):
    table[key] = table.get(key,h) & h

def certify(t):
    Y = grid(t)
    Z = [tuple(y[i] for i in free) for y in Y]
    zero, S0 = (0,)*12, (0,)*3
    template = forms(zero,S0)
    der = [forms(zero,s) for s in ((1,0,0),(0,1,0),(0,0,1))]
    groups = []
    offset = 0
    for j,g in enumerate(template):
        h, = [h for h in range(3) if any(der[h][j])]
        slopes = der[h][j]
        assert set(slopes) <= {-1,0,1}
        groups.append((h,tuple(zip(range(offset,offset+len(g)),slopes))))
        offset += len(g)
    N = list(zip(*(sum(forms(y,S0),[]) for y in unit)))
    full = (1<<len(Y))-1
    HP, hpindex = [], {}
    def plane(n,k):
        w = tuple(n[i]-(n[3] if i<8 else 0)-(n[11] if i>=4 else 0) for i in free)
        rhs = k-t*(n[3]+n[11])
        key = w,rhs
        if key not in hpindex:
            hpindex[key] = len(HP)
            HP.append(key)
        return 1<<hpindex[key]
    baseH = 0
    for e in unit:
        baseH |= plane(tuple(-v for v in e),0)
    tables = []
    D = 0
    for n in N:
        vals = [dot(n,y) for y in Y]
        lo,hi = min(vals),max(vals)
        D = max(D,abs(lo),abs(hi))
        tab,H = {},0
        for k in reversed(range(lo,hi)):
            H |= plane(n,k)
            tab[k] = (sum(1<<i for i,v in enumerate(vals) if v<=k),H)
        tables.append((lo,hi,tab))
    cap = 2*D+1
    # For S>cap, -S terms are vacuous. If a +S term is present,
    # feasibility forces gap>=S-D>D; keep gap-S (clipped above at D)
    # while replacing S by cap. Otherwise keeping min(gap,D) suffices.
    local = []
    for h in range(3):
        options = {}
        for S in range(cap+1):
            partial = {full:0}
            for j,(owner,terms) in enumerate(groups):
                if owner!=h:
                    continue
                choices = {}
                for gap in (range(1) if j<3 else range(D+S+1)):
                    mask,H = full,0
                    for i,c in terms:
                        lo,hi,tab = tables[i]
                        k = gap-c*S
                        if k<lo:
                            mask = 0
                            break
                        if k<hi:
                            b,K = tab[k]
                            mask &= b
                            H |= K
                    if mask.bit_count()>=3:
                        merge(choices,mask,H)
                nxt = {}
                for p,H in partial.items():
                    for q,K in choices.items():
                        z = p&q
                        if z.bit_count()>=3:
                            merge(nxt,z,H|K)
                partial = nxt
            for p,H in partial.items():
                merge(options,p,H)
        local.append(options)
    routes = defaultdict(set)
    route_count = 0
    for (p,H),(r,J) in product(local[0].items(),local[2].items()):
        v = p&r
        if v.bit_count()<3:
            continue
        for q,K in local[1].items():
            z = v&q
            if z.bit_count()==3:
                routes[z].add(baseH|H|J|K)
                route_count += 1
    eq = [sum(1<<j for j,(w,k) in enumerate(HP) if dot(w,y)==k) for y in Z]
    dirs = []
    for w,k in HP:
        d = reduce(gcd,w,0)
        dirs.append(tuple(x//d for x in w))

    @cache
    def dimension_cert(E,need):
        rows = sorted({dirs[i] for i in indices(E)})
        opposite = set(rows)
        if rank101(w for w in rows if tuple(-x for x in w) in opposite)>=need:
            return True
        if rank101(rows)<need:
            return False
        # The LP proposes multipliers; only exact nonnegative integer
        # relations and modular rank lower bounds certify an equality.
        a = np.array(rows,dtype=float).T
        n = len(rows)
        sol = linprog([0]*n+[-1]*n,A_eq=np.hstack((a,a)),b_eq=np.zeros(10),
                      bounds=[(0,None)]*n+[(0,1)]*n,method="highs")
        assert sol.success
        weights = [Fraction(float(x)).limit_denominator(100000)
                   for x in sol.x[:n]+sol.x[n:]]
        den = lcm(*(x.denominator for x in weights))
        coeff = [int(x*den) for x in weights]
        assert min(coeff)>=0 and all(dot(coeff,col)==0 for col in zip(*rows))
        return rank101(w for w,c in zip(rows,coeff) if c)>=(need)

    hist, unresolved = Counter(), []
    for mask,paths in routes.items():
        I = list(indices(mask))
        a,b,c = (Z[i] for i in I)
        d,e = [v-u for u,v in zip(a,b)], [v-u for u,v in zip(a,c)]
        index = reduce(gcd,(d[i]*e[j]-d[j]*e[i] for i,j in combinations(range(10),2)),0)
        if index:
            assert index==1  # The triangle spans the entire affine-plane lattice.
            need,kind = 8,"unimodular triangle"
            facets = [eq[I[(i+1)%3]] & eq[I[(i+2)%3]] & ~eq[I[i]] for i in range(3)]
        else:
            j = next(i for i in range(10) if d[i] or e[i])
            lo,mid,hi = sorted(I,key=lambda i:Z[i][j])
            step = tuple(v-u for u,v in zip(Z[lo],Z[mid]))
            assert step==tuple(v-u for u,v in zip(Z[mid],Z[hi])) and reduce(gcd,step,0)==1
            need,kind = 9,"length-two lattice segment"
            facets = [eq[lo] & ~eq[hi], eq[hi] & ~eq[lo]]
        common_eq = reduce(int.__and__,(eq[i] for i in I))
        def hull_cert(H):
            # First trap the polytope in the affine span. Within that span,
            # each indicated halfspace supports an edge of the triangle
            # (respectively an endpoint of the segment) on the correct side.
            return all(H&side for side in facets) and dimension_cert(H&common_eq,need)
        if hull_cert(reduce(int.__and__,paths)):
            hist[kind,"joint certificate"] += 1
        elif all(hull_cert(H) for H in paths):
            hist[kind,"split certificate"] += 1
        else:
            unresolved.append((I,kind))
    print("cuts",(t,t),"truncated odd deficits",cap,"routes",route_count,
          "distinct 3-point sets",len(routes),"exact real hull certificates",dict(hist),
          "unresolved",len(unresolved),unresolved[:5],flush=True)

certify(1)
certify(2)

examples = [
    ((2,2,1,1,0,0),(8,6,5,3,2,0),(9,8,6,4,2,1)),
    ((15,12,9,6,3,0),(15,12,9,6,3,0),(30,22,20,10,6,2))
]
for la,mu,nu in examples:
    s = [0]
    for a,b,c in zip(la,mu,nu):
        s.append(s[-1]+a+b-c)
    assert s[2]==s[4] and s[6]==0
    bounds = [0,0,0]+[v for i in range(5)
                       for v in (la[i]-la[i+1],mu[i]-mu[i+1])]
    print("example",(la,mu,nu),"scale-one crossing arrays",
          [y for y in grid(s[2]) if all(max(group)<=k
           for group,k in zip(forms(y,(s[1],s[3],s[5])),bounds))],flush=True)
```
