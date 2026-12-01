```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod
import sympy as sp

t = sp.Symbol("t")

def experiment(s):
    m, r = 2*s, 4*s
    d, k = r-1, (r-1)//2
    grid = (m, m+1, 4*s, 16*s, 64*s)
    du, dv = 3*(m-1), 2*(m-1)

    @cache
    def rank(z):
        n = sum(z)
        pair = max(z[i]+z[j] for i in range(3) for j in range(i+1, 5))
        return min(n, m+n-max(z), 3*s+n-pair, r)

    flats = []
    for a in combinations_with_replacement(range(m+1), 3):
        for b in combinations_with_replacement(range(m+1), 2):
            z = a+b
            j = rank(z)
            if all(rank(z[:i]+(h+1,)+z[i+1:]) > j
                   for i,h in enumerate(z) if h < m):
                flats.append((j,z))
    flats.sort()
    assert flats[-1] == (r,(m,)*5)

    # Every flat with all blocks partial has Boolean lower interval.
    ids, ranks, nodes = {}, list(range(r)), []
    for j,z in flats:
        if m not in z:
            assert j == sum(z)
            idx = j
        else:
            idx = len(ranks)
            ranks.append(j)
            nodes.append((idx,z))
        for a,b in product(set(permutations(z[:3])),set(permutations(z[3:]))):
            ids[a+b] = idx

    signatures, plans = {}, []
    for idx,z in nodes:
        edges = Counter()
        for y in product(*(range(h+1) for h in z)):
            child = ids.get(y)
            if child is None or y == z:
                continue
            assert ranks[child] < ranks[idx]
            sig = tuple(tuple(sorted(y[i] for i in group
                                     if z[i] == m and 0 < y[i] < m))
                        for group in (range(3),range(3,5)))
            w = signatures.setdefault(sig,len(signatures))
            edges[child,w] += prod(comb(h,j) for h,j in zip(z,y) if h < m)
        plans.append((ranks[idx],[(ranks[c],c,w,n) for (c,w),n in edges.items()]))

    # Integer packing is exact: by (4.9), H*(1) <= 2^r times the
    # number of maximal chains, which is at most |E|^r.
    bits = r*((5*max(grid)).bit_length()+1)+2
    B = 1 << bits
    K = [0]+[(-1)**(g+1)*((B**(g+1)-1)//(B-1)) for g in range(1,r+1)]
    boolean = [1]
    for j in range(1,r):
        boolean.append(sum(comb(j,h)*boolean[h]*K[j-h] for h in range(j)))

    @cache
    def calc(u,v):
        C = {n:[comb(n,j) for j in range(m)] for n in (u,v)}
        weights = [0]*len(signatures)
        for (a,b),i in signatures.items():
            weights[i] = prod(C[u][j] for j in a)*prod(C[v][j] for j in b)
        F = boolean.copy()
        for j,edges in plans:
            sums = [0]*j
            for h,c,w,n in edges:
                sums[h] += n*weights[w]*F[c]
            F.append(sum(K[j-h]*e for h,e in enumerate(sums)))
        # Both forms of (4.7), keeping the top term exactly once.
        packed = F[-1]+sum((-B)**(r-h)*e for h,e in enumerate(sums))
        assert B*packed == F[-1]+sum((-1)**(r-h)*e for h,e in enumerate(sums))
        H = tuple((packed >> (i*bits)) & (B-1) for i in range(r))
        assert packed >> (r*bits) == 0 and H == H[::-1]
        g = []
        for j in range(k+1):
            g.append(H[j]-sum(g[i]*comb(d-2*i,j-i) for i in range(j)))
        assert min(g) > 0
        return H,tuple(g)

    def variations(values):
        signs = [1 if a>0 else -1 for a in values if a]
        return sum(a!=b for a,b in zip(signs,signs[1:]))

    counts = Counter()
    for u,v in product(grid,repeat=2):
        H,g = calc(u,v)
        P = sp.Poly.from_list(g[::-1],gens=t,domain=sp.QQ)
        Q = P.sqf_part()
        st = Q.sturm()
        L = variations([f.LC()*(-1)**f.degree() for f in st])
        R = variations([f.TC() for f in st])
        counts[Q.degree(),L,R] += 1
        if L-R != Q.degree():
            print("CANDIDATE",s,u,v,"H ascending",H,"gamma",g,
                  "squarefree degree and variations",Q.degree(),L,R,flush=True)
    print("s",s,"flat orbits",len(flats),"labelled profiles",len(ids),
          "grid (squarefree degree,V(-inf),V(0))",dict(counts),flush=True)
    print("at u=v=",m,"H ascending",calc(m,m)[0],"gamma",calc(m,m)[1],flush=True)

    # Along a nested flag a coordinate goes partial -> full at most once.
    # Only that step can contribute a variable binomial, of degree <= m-1.
    # Thus these finite differences recover the entire bivariate gamma.
    def diffs(row):
        out = []
        while row:
            out.append(row[0])
            row = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(row,row[1:])]
        return out
    rows = [diffs([calc(m+i,m+j)[1] for j in range(dv+1)]) for i in range(du+1)]
    N = {(i,j):g for j in range(dv+1)
         for i,g in enumerate(diffs([row[j] for row in rows])) if any(g)}
    for u,v in product(grid,repeat=2):
        pred = [0]*(k+1)
        for (i,j),g in N.items():
            w = comb(u-m,i)*comb(v-m,j)
            for h in range(k+1):
                pred[h] += w*g[h]
        assert tuple(pred) == calc(u,v)[1]
    print("Newton support",len(N),"actual degrees u,v,total",
          max(i for i,j in N),max(j for i,j in N),max(i+j for i,j in N),flush=True)

    # Seek rational separators with a common sign on all nonzero
    # coefficient polynomials in the shifted binomial basis.
    fracs = sorted({Fraction(a,b) for a in range(1,21) for b in range(1,97)}
                   | {Fraction(a,1 << h) for a in range(1,16) for h in range(1,18)})
    def scaled(g,a,b):
        return sum(c*(-a)**h*b**(k-h) for h,c in enumerate(g))
    def certify(label,data):
        ps = list(data.values())
        base = data[0,0]
        if min(g[k] for g in ps)<0 or min(g[0] for g in ps)<0:
            print(label,"endpoint coefficient sign failed",flush=True)
            return
        runs = [(1,[])]
        for f in fracs:
            a,b = f.numerator,f.denominator
            weights = [(-a)**h*b**(k-h) for h in range(k+1)]
            sign0 = sum(x*y for x,y in zip(weights,base))
            if not sign0:
                continue
            sig = 1 if sign0>0 else -1
            if all(sig*sum(x*y for x,y in zip(weights,g))>=0 for g in ps):
                if runs[-1][0]!=sig:
                    runs.append((sig,[]))
                runs[-1][1].append(f)
        if len(runs)<k:
            print(label,"only",len(runs)-1,"common interior sign changes",flush=True)
            return
        chosen = []
        for sig,fs in runs[1:k]:
            f = min(fs,key=lambda f:(max(f.numerator,f.denominator),
                                     f.numerator+f.denominator))
            a,b = f.numerator,f.denominator
            vals = [sig*scaled(g,a,b) for g in ps]
            chosen.append((str(-f),sig,min(vals),sig*scaled(base,a,b)))
        print(label,"nonzero coefficient polynomials",len(ps),
              "endpoint minima (constant,leading)",(min(g[0] for g in ps),min(g[k] for g in ps)),
              "separators (t,sign,min signed scaled coefficient,signed scaled base)",
              chosen,flush=True)
    certify("full quadrant",N)
    certify("u=2s ray",{ij:g for ij,g in N.items() if ij[0]==0})

for s in (2,3):
    experiment(s)
```
