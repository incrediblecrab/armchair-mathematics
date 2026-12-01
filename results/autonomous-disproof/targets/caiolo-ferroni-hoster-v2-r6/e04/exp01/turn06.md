```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from fractions import Fraction
from math import comb, ceil, log2
from time import monotonic
import numpy as np
import sympy as sp

E = tuple(combinations(range(4), 2))
OUT = tuple(tuple(a for a in range(4) if a not in edge) for edge in E)

def test(k):
    r = 2*k
    W = tuple(tuple(comb(k,a-l) if a >= l else 0 for a in range(k))
              for l in range(k))
    indices = list(combinations_with_replacement(range(k),4))
    triples = [q for q in product(range(k+1),repeat=3)
               if all(a+b <= k for a,b in combinations(q,2))]
    J = tuple(np.array(s) for s in zip(*triples))
    caps = tuple(k-np.maximum(J[i],J[j]) for i,j in combinations(range(3),2))

    @lru_cache(None)
    def conv(A,B):
        out = [0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            if a:
                for j,b in enumerate(B):
                    out[i+j] += a*b
        return tuple(out)

    def geometry(idx):
        A = [W[i] for i in idx]
        four = conv(conv(A[0],A[1]),conv(A[2],A[3]))
        others = []
        for i in range(4):
            a,b,c = [A[j] for j in range(4) if j != i]
            others.append(conv(conv(a,b),c))
        edges = [(idx[i],idx[j],idx[h],idx[l])
                 for (i,j),(h,l) in zip(E,OUT)]
        return four,others,edges

    geo = {idx:geometry(idx) for idx in indices}
    def at(p,b):
        # If y=p/b, T_m is b^m times the gamma-basis evaluation of
        # 1+x+...+x^m. This avoids packed coefficient arithmetic entirely.
        T = [1,b]
        for m in range(2,r+1):
            T.append(b*T[-1] - p*b*T[-2])
        C = [(-1)**m*t for m,t in enumerate(T)]
        U = [0]+[(-1)**(m+1)*T[m-1] for m in range(1,r+1)]
        F = [1]
        for v in range(1,r):
            F.append(-sum(comb(v,h)*F[h]*C[v-h] for h in range(v)))
        S = []
        for A in W:
            s = []
            for v in range(k):
                z = sum(comb(v,h)*A[j]*F[j+h]*C[k+v-j-h]
                        for h in range(v+1) for j in range(k))
                s.append(-z-sum(comb(v,h)*s[h]*C[v-h] for h in range(v)))
            S.append(s)

        @lru_cache(None)
        def delta(i,j,d):
            t = r-d
            ab = conv(W[i],W[j])
            def old(u,h):
                z = ab[u]*F[u+h] if u < len(ab) else 0
                if u >= k:
                    z += W[j][u-k]*S[i][u-k+h]+W[i][u-k]*S[j][u-k+h]
                return z
            f,cor = [],[]
            for v in range(d):
                z = sum(comb(v,h)*old(u,h)*C[t+v-u-h]
                        for h in range(v+1) for u in range(t))
                f.append(-z-sum(comb(v,h)*f[h]*C[v-h] for h in range(v)))
                cor.append(f[v]*U[d-v]-sum(old(u,v)*U[r-u-v] for u in range(t,r-v)))
            return tuple(cor)

        @lru_cache(None)
        def edge_row(i,j,h,l):
            out = conv(W[h],W[l])
            return tuple(sum(z*out[v] for v,z in enumerate(delta(i,j,d)))
                         for d in range(k+1))

        bool_terms = [F[j]*U[r-j] for j in range(r)]
        single_terms = [[s[v]*U[k-v] for v in range(k)] for s in S]
        def parts(idx):
            four,others,keys = geo[idx]
            base = sum(z*w for z,w in zip(bool_terms,four))
            for i,out in zip(idx,others):
                base += sum(z*w for z,w in zip(single_terms[i],out))
            return base,[edge_row(*key) for key in keys]
        return parts

    u,v = k//2+1,k-(k//2+1)
    ds = (u,v,v,v,v,u)
    zero = (0,0,0,0)
    vals = []
    for j in range(k):
        base,rows = at(j,1)(zero)
        vals.append(base+sum(row[d] for row,d in zip(rows,ds)))
    z = sp.Symbol("z")
    P = sp.Poly(sp.interpolate(list(enumerate(vals)),z),z,domain=sp.ZZ)
    assert P.degree() == k-1
    if k == 5:
        assert P.all_coeffs()[::-1] == [88592,57515125,1719548109,7584420693,4717854112]
    rr = np.roots([float(q) for q in P.all_coeffs()])
    assert max(abs(rr.imag)) < 1e-8 and max(rr.real) < 0
    roots = sorted(-rr.real)

    def min_legal(base,rows):
        a,b,c,d,e,f = [np.array(q,dtype=object) for q in rows]
        star = a[J[0]]+b[J[1]]+c[J[2]]
        tri = d[J[0]]+e[J[1]]+f[J[2]]
        grid = np.full((k+1,)*3,max(tri)+1,dtype=object)
        grid[J] = tri
        for axis in range(3):
            grid = np.minimum.accumulate(grid,axis=axis)
        return base+min(star+grid[caps])

    def certify(q,sgn):
        parts = at(q.numerator,q.denominator)
        dp = 0
        for idx in indices:
            base,rows = parts(idx)
            if sgn < 0:
                base = -base
                rows = [tuple(-z for z in row) for row in rows]
            bound = base+sum(min(row) for row in rows)
            if bound < (idx == zero) or idx == zero:
                bound = min_legal(base,rows)
                dp += 1
            if bound < (idx == zero):
                return False,(idx,bound)
            if idx == zero:
                const = bound
        return True,(const,dp)

    probes,constants = [],[]
    for i in range(k):
        if i == 0:
            candidates = [Fraction(0)]
        elif i == k-1:
            candidates = [-Fraction(2)**ceil(log2(16*roots[-1]))]
        else:
            candidates = []
            for alpha in (0.5,0.35,0.65,0.2,0.8,0.1,0.9):
                t = roots[i-1]**(1-alpha)*roots[i]**alpha
                candidates += [-Fraction(2)**round(log2(t)),
                               -Fraction(float(t)).limit_denominator(max(32,ceil(5/t)))]
        for q in dict.fromkeys(candidates):
            if probes and q >= probes[-1]:
                continue
            ok,detail = certify(q,(-1)**i)
            if ok:
                probes.append(q)
                constants.append(detail[0])
                break
        else:
            print("NO COMMON PROBE FOUND",k,i,"last failed binomial row",detail,
                  "previous probes",probes,flush=True)
            return
    print("k",k,"sorted binomial rows",len(indices),"unbounded sizes; certified probes",
          [str(q) for q in probes],"minimum G(0)",constants[0],
          "minimum signed last evaluation",constants[-1],
          "elapsed",round(monotonic()-start,1),flush=True)

start = monotonic()
for k in (5,8,9,10,11,12):
    test(k)
```
