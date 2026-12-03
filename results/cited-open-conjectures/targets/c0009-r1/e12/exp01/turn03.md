```python
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

@lru_cache(None)
def end_clauses(k, s, u, v, z):
    # Variables are blue entries of A (first interface), B (last interface),
    # and C (closing interface), with 1-based row-major numbering.
    widths = (s,u,v,z)
    off = {(0,1):0, (2,3):s*u, (0,3):s*u+v*z}
    a = k+1
    order = [i//2 if i%2 == 0 else k-i//2 for i in range(a)]
    masks = set()
    for c0 in range(min(s,a)+1):
        for c1 in range(min(u,a-c0)+1):
            for c2 in range(min(v,a-c0-c1)+1):
                c3 = a-c0-c1-c2
                if c3 > z:
                    continue
                occ = (c0,c1,c2,c3)
                labels = [g for g,c in enumerate(occ) for _ in range(c)]
                choices = [tuple(combinations(range(w),c)) for w,c in zip(widths,occ)]
                for o in (order, [k-i for i in order]):
                    edges = []
                    for i,j in zip(o,o[1:]):
                        i,j = sorted((i,j))
                        g,h = labels[i],labels[j]
                        if g == h:
                            continue
                        if (g,h) not in off:
                            break
                        edges.append((off[g,h],widths[h],i,j))
                    else:
                        for parts in product(*choices):
                            ix = sum(parts,())
                            masks.add(sum(1 << (d+ix[i]*w+ix[j]) for d,w,i,j in edges))
    minimal = set()
    for x in sorted(masks,key=int.bit_count):
        y = (x-1)&x
        while y and y not in minimal:
            y = (y-1)&x
        if y not in minimal:
            minimal.add(x)
    return [[i+1 for i in range(x.bit_length()) if x>>i&1] for x in minimal]

def test(k, s, u, v, z, holes, budget):
    # No choice of b. If the strict middle blocks have total deficit 'holes',
    # the second-to-penultimate Boolean product contains a matching of size t.
    # Pad all interior layers to k with universal dummies. A Hall violation
    # at a padded interface would give an actual red clique of size k+1.
    # Compose perfect matchings and discard tracks meeting any dummy.
    t = u+v-k-holes
    assert t > 0
    A = lambda i,h: 1+i*u+h
    B = lambda j,l: 1+s*u+j*z+l
    C = lambda i,l: 1+s*u+v*z+i*z+l
    G = lambda h,j: 1+s*u+v*z+s*z+h*v+j
    with Solver(name='cadical195', bootstrap_with=end_clauses(k,s,u,v,z)) as sol:
        for i,h,j,l in product(range(s),range(u),range(v),range(z)):
            sol.add_clause([-A(i,h),-G(h,j),-B(j,l),-C(i,l)])
        for h,j in product(range(u),range(v)):
            # An internal track may replace its first vertex by row zero
            # when the second block is full, or its last vertex by the last
            # column when the penultimate block is full.
            if u == k and h:
                sol.add_clause([-G(h,j),G(0,j)])
            if v == k and j != v-1:
                sol.add_clause([-G(h,j),G(h,v-1)])
        # Konig: hitting every rectangle whose two side sizes sum to u+v-t+1
        # is equivalent to G having a matching of size >= t.
        for p in range(1,u+1):
            q = u+v-t+1-p
            if 1 <= q <= v:
                for X,Y in product(combinations(range(u),p),combinations(range(v),q)):
                    sol.add_clause([G(h,j) for h in X for j in Y])
        sol.conf_budget(budget)
        ans = sol.solve_limited()
        return ('UNSAT' if ans is False else 'RELAXED SAT' if ans else 'UNKNOWN',
                sol.accum_stats()['conflicts'])

for k in (4,5,6,7,8):
    start = monotonic()
    D = (k+1)//2
    stats = Counter()
    for ds in range(1,D):
        for dz in range(1,D-ds+1):
            for du in range(D-ds-dz+1):
                for dv in range(D-ds-dz-du+1):
                    if (ds,du) > (dz,dv):
                        continue
                    holes = D-ds-dz-du-dv
                    w = (k-ds,k-du,k-dv,k-dz)
                    res,conf = test(k,*w,holes,38000 if k <= 7 else 14000)
                    stats[res] += 1
                    print("k",k,"outer four widths",w,"strict-middle deficit",holes,
                          res,"conflicts",conf,flush=True)
    print("ALL-B MATCHING RELAXATION",k,dict(stats),
          "seconds",round(monotonic()-start,2),flush=True)
```
