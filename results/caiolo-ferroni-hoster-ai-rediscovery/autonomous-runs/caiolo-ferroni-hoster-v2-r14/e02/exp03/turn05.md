```python
from itertools import combinations, product
from functools import cache
from hashlib import sha256
from math import comb
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix

# Exact finite-q tests on half-density cores without pencil symmetry.
# Include cores disjoint from BOTH supporting planes. For those cores
# a plane need not be spanned by old points, so allow separate chambers
# m=0,1,2 and m>=3, and likewise for n.
def experiment(q):
    def rref_rows(r):
        for piv in combinations(range(5), r):
            free = [(i,j) for i in range(r) for j in range(piv[i]+1,5)
                    if j not in piv]
            for vals in product(range(q), repeat=len(free)):
                rows = [[0]*5 for _ in piv]
                for i,k in enumerate(piv):
                    rows[i][k] = 1
                for (i,j),v in zip(free,vals):
                    rows[i][j] = v
                yield rows

    pts = [tuple(rows[0]) for rows in rref_rows(1)]
    idx = {p:i for i,p in enumerate(pts)}
    def pmask(rows):
        mask = 0
        for first in range(len(rows)):
            for tail in product(range(q), repeat=len(rows)-first-1):
                co = (1,)+tail
                p = tuple(sum(c*v[j] for c,v in zip(co,rows[first:])) % q
                          for j in range(5))
                mask |= 1 << idx[p]
        return mask

    levels = [[pmask(rows) for rows in rref_rows(r)] for r in range(6)]
    sub = sum(levels,[])
    ranks = np.array([r for r,l in enumerate(levels) for _ in l], dtype=np.int64)
    size_rank = {(q**r-1)//(q-1):r for r in range(6)}
    P = sum(1<<i for i,p in enumerate(pts) if p[3:] == (0,0))
    Q = sum(1<<i for i,p in enumerate(pts) if p[:2] == (0,0))
    a = np.array([size_rank[(s&P).bit_count()] for s in sub])
    b = np.array([size_rank[(s&Q).bit_count()] for s in sub])
    # Zeta operator on ALL rational subspaces, independent of the core.
    col,ptr = [],[0]
    for s in sub:
        col.extend(i for i,t in enumerate(sub) if t&s == t)
        ptr.append(len(col))
    Z = csr_matrix((np.ones(len(col), dtype=np.int64),col,ptr),
                   shape=(len(sub),len(sub)))

    def hashcore(allowed,seed):
        order = sorted((i for i in range(len(pts)) if allowed>>i&1),
                       key=lambda i:sha256(bytes([seed,q,*pts[i]])).digest())
        k = (len(pts)+1)//2
        assert len(order) >= k
        return sum(1<<i for i in order[:k])

    allpts = sub[-1]
    suite = [("hash0",hashcore(allpts,0)),("hash1",hashcore(allpts,1)),
             ("holes",hashcore(allpts & ~(P|Q),0))]
    if q == 2:
        suite.append(("pencil",sum(1<<i for i,p in enumerate(pts)
                                  if p[3]*p[4] == 0)))

    for name,core in suite:
        @cache
        def span_index(trace):
            return next(i for i,s in enumerate(sub) if s&trace == trace)
        inds = [span_index(s&core) for s in sub]
        t,ap,bq = ranks[inds],a[inds],b[inds]
        assert t[-1] == 5

        def gamma(m,n):
            # For an old trace of rank t and i,j generic points the rank is
            # min(t+i+j, dim(T+P)+j, dim(T+Q)+i, 5), by independent generic
            # column expansion. Keep an ambient flat iff its trace spans it.
            types = []
            for i,j in product(range(m+1),range(n+1)):
                valid = (np.where(a==3,i==m,a+i<=2)
                         & np.where(b==3,j==n,b+j<=2))
                r = ranks+(a<3)*i+(b<3)*j
                tr = np.minimum.reduce([t+i+j, t+3-ap+j, t+3-bq+i,
                                        np.full_like(t,5)])
                for d in range(1,5):
                    take = valid & (r==d) & (tr==d)
                    if np.any(take):
                        types.append((d,i,j,take))

            # Props. 4.6 and 4.7, separately from the flag-h calculation:
            # F* is obtained by incidence inversion; H*(0),H*(1),H*(-1)
            # are then A,16A+4B+C,C. A lifted zeta sum chooses subsets
            # of the upper flat's actual generic labels in each color.
            xs = (0,1,-1)
            def weight(d,strict_top):
                return np.array([(-1)**(d+1)*sum(x**k for k in
                                 range(d+1-int(strict_top))) for x in xs])
            zetaF = [(0,0,0,np.ones((len(sub),3),dtype=np.int64))]
            for d,i,j,take in sorted(types,key=lambda v:v[0]):
                F = np.zeros((len(sub),3),dtype=np.int64)
                for e,k,l,U in zetaF:
                    if e < d and k <= i and l <= j:
                        F[take] += comb(i,k)*comb(j,l)*U[take]*weight(d-e,False)
                zetaF.append((d,i,j,Z@F))
            H = sum(comb(m,k)*comb(n,l)*U[-1]*weight(5-e,True)
                    for e,k,l,U in zetaF)
            A,H1,C = map(int,H)
            assert (H1-16*A-C)%4 == 0
            return A,(H1-16*A-C)//4,C

        # Do not assume the degree bound across the small-size chambers.
        # For m>=3 the m points span P even without any retained point on P;
        # only up to two labels occur before saturation. Same for n>=3.
        vals = {(m,n):gamma(m,n) for m,n in product(range(7),repeat=2)}
        def nd(row):
            out = []
            while row:
                out.append(row[0])
                row = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(row,row[1:])]
            return out
        def rect(tab):
            return list(zip(*(nd(list(c)) for c in zip(*(nd(r) for r in tab)))))
        def val(c,x,y):
            return tuple(sum(comb(x,i)*comb(y,j)*v[k] for i,row in enumerate(c)
                             for j,v in enumerate(row)) for k in range(3))
        neg = nonzero = 0
        minconst = None
        for m0,n0 in product(range(4),repeat=2):
            X = range(3) if m0 == 3 else range(1)
            Y = range(3) if n0 == 3 else range(1)
            c = rect([[vals[m0+i,n0+j] for j in Y] for i in X])
            DX,DY = range(2*len(X)-1),range(2*len(Y)-1)
            def margin(i,j):
                A,B,C = val(c,i,j)
                return (B*B-4*A*C,)
            dc = rect([[margin(i,j) for j in DY] for i in DX])
            for i,j in product(range(4) if m0==3 else X,range(4) if n0==3 else Y):
                assert val(c,i,j)==vals[m0+i,n0+j]
            v = [v for row in dc for (v,) in row if v]
            neg += sum(x<0 for x in v)
            nonzero += len(v)
            const = dc[0][0][0]
            minconst = const if minconst is None else min(minconst,const)
        if name == "pencil":
            assert vals[2,2] == (2949,23754,8910)
        sample = min((Fraction(B*B,4*A*C),m,n) for (m,n),(A,B,C) in vals.items())
        print(q,name,"core/P/Q sizes",core.bit_count(),(core&P).bit_count(),
              (core&Q).bit_count(),"Gamma00",vals[0,0],"Gamma33",vals[3,3],
              "D piecewise Newton nonzero, negative, min constant:",
              nonzero,neg,minconst,"min sampled ratio,m,n",sample,flush=True)

for q in (2,3):
    experiment(q)
```
