```python
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from math import comb, log2, ceil
from time import monotonic
import numpy as np

E = tuple(combinations(range(4), 2))
OUT = tuple(tuple(a for a in range(4) if a not in edge) for edge in E)

def uniform_reference(k):
    # All n_i=k and no defects gives U_(2k,4k). Proposition 6.9.
    r, n = 2*k, 4*k
    h = [comb(n-1,r-1)] + [0]*(r-1)
    A = [1]
    for j in range(r-1):
        m = comb(n,j)*comb(n-j-1,r-j-1)
        for t,c in enumerate(A):
            for b in range(1,r-j):
                h[t+b] += m*c
        A = [((a+1)*A[a] if a < len(A) else 0)
             + ((j+1-a)*A[a-1] if a else 0) for a in range(j+1)]
    assert h == h[::-1]
    g = []
    for i in range(k):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    return g

def test(k):
    t0 = monotonic()
    r = 2*k
    W = tuple(tuple(comb(k,a-l) if a >= l else 0 for a in range(k)) for l in range(k))
    J = tuple(np.array(s) for s in zip(*(q for q in product(range(k+1),repeat=3)
                if all(a+b <= k for a,b in combinations(q,2)))))
    caps = tuple(k-np.maximum(J[i],J[j]) for i,j in combinations(range(3),2))

    @lru_cache(None)
    def conv(A,B):
        out = [0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            if a:
                for j,b in enumerate(B):
                    out[i+j] += a*b
        return tuple(out)

    zero = (0,0,0,0)
    geo = []
    for idx in combinations_with_replacement(range(k),4):
        # A proper old flat has effective size at most r-1. A new pair flat
        # has inside rank t and v<r-t outsiders, and uses inside subflats
        # of effective size <=t-1. Higher total binomial rows vanish.
        if sum(idx) >= r:
            continue
        A = [W[i] for i in idx]
        four = conv(conv(A[0],A[1]),conv(A[2],A[3]))[:r]
        outside = []
        for i in range(4):
            a,b,c = [A[j] for j in range(4) if j != i]
            outside.append(conv(conv(a,b),c)[:k])
        keys = tuple((idx[i],idx[j],idx[h],idx[l]) for (i,j),(h,l) in zip(E,OUT))
        geo.append((idx,four,outside,keys))

    gref = uniform_reference(k)
    roots = np.roots([float(q) for q in gref[::-1]])
    assert max(abs(roots.imag)) < 1e-8 and max(roots.real) < 0
    roots = sorted(-roots.real)

    def verify(q,sgn):
        p,b = q.numerator,q.denominator
        T = [1,b]
        for j in range(2,r+1):
            T.append(b*T[-1]-p*b*T[-2])
        C = [(-1)**j*t for j,t in enumerate(T)]
        U = [0]+[(-1)**(j+1)*T[j-1] for j in range(1,r+1)]
        F = [1]
        for v in range(1,r):
            F.append(-sum(comb(v,h)*F[h]*C[v-h] for h in range(v)))
        S = []
        for A in W:
            z = []
            for v in range(k):
                w = sum(comb(v,h)*A[j]*F[j+h]*C[k+v-j-h]
                        for h in range(v+1) for j in range(k))
                z.append(-w-sum(comb(v,h)*z[h]*C[v-h] for h in range(v)))
            S.append(z)

        @lru_cache(None)
        def delta(i,j,d):
            t = r-d
            ab = conv(W[i],W[j])
            def old(u,h):
                a = ab[u]*F[u+h] if u < len(ab) else 0
                if u >= k:
                    a += W[j][u-k]*S[i][u-k+h]+W[i][u-k]*S[j][u-k+h]
                return a
            f,cor = [],[]
            for v in range(d):
                w = sum(comb(v,h)*old(u,h)*C[t+v-u-h]
                        for h in range(v+1) for u in range(t))
                f.append(-w-sum(comb(v,h)*f[h]*C[v-h] for h in range(v)))
                cor.append(f[v]*U[d-v]-sum(old(u,v)*U[r-u-v] for u in range(t,r-v)))
            return tuple(cor)

        @lru_cache(None)
        def edge(i,j,h,l):
            out = conv(W[h],W[l])
            row = tuple(sgn*sum(z*out[v] for v,z in enumerate(delta(i,j,d)))
                        for d in range(k+1))
            return min(row),row

        fterms = [sgn*F[j]*U[r-j] for j in range(r)]
        sterms = [[sgn*s[v]*U[k-v] for v in range(k)] for s in S]
        quadratic = False
        for idx,four,outs,keys in geo:
            base = sum(z*w for z,w in zip(fterms,four))
            base += sum(sum(z*w for z,w in zip(sterms[i],out)) for i,out in zip(idx,outs))
            rows = [edge(*key) for key in keys]
            lower = base+sum(m for m,row in rows)
            if idx == zero:
                expected = sgn*sum(c*p**j*b**(r-1-j) for j,c in enumerate(gref))
                assert base == expected
                v = rows[0][1]
                quadratic = v[k] <= 0 and all(k*k*z >= d*d*v[k] for d,z in enumerate(v))
            if lower >= (idx == zero) and idx != zero:
                continue
            a1,a2,a3,a4,a5,a6 = [np.array(row,dtype=object) for m,row in rows]
            star = a1[J[0]]+a2[J[1]]+a3[J[2]]
            tri = a4[J[0]]+a5[J[1]]+a6[J[2]]
            grid = np.full((k+1,)*3,max(tri)+1,dtype=object)
            grid[J] = tri
            for axis in range(3):
                grid = np.minimum.accumulate(grid,axis=axis)
            lower = base+min(star+grid[caps])
            if lower < (idx == zero):
                return False,(idx,lower)
            if idx == zero:
                merged = base+2*rows[0][1][k]
                if quadratic:
                    assert lower == merged
                attains = (lower == merged)
                const = lower
        return True,(const,attains,quadratic)

    probes,extrema,quadratics = [],[],[]
    for i in range(k):
        if i == 0:
            candidates = [Fraction(0)]
        elif i == k-1:
            candidates = [-Fraction(2)**(ceil(log2(roots[-1]))+j) for j in (4,6,8)]
        else:
            candidates = []
            for a in (.5,.38,.62,.25,.75,.12,.88):
                t = roots[i-1]**(1-a)*roots[i]**a
                candidates += [-Fraction(2)**round(log2(t)),
                               -Fraction(float(t)).limit_denominator(max(64,ceil(8/t)))]
        for q in dict.fromkeys(candidates):
            if probes and q >= probes[-1]:
                continue
            ok,info = verify(q,(-1)**i)
            if ok:
                probes.append(q)
                extrema.append(info[1])
                quadratics.append(info[2])
                break
        else:
            print("uncertified k,probe index,last obstruction",k,i,info,
                  "certified prefix",[str(q) for q in probes],flush=True)
            return
    print("k",k,"rows of total index < 2k",len(geo),
          "probes",[str(q) for q in probes],
          "constant-row minima attained at two merged pairs",sum(extrema),"/",k,
          "proved by quadratic edge bound",sum(quadratics),"/",k,
          "seconds",round(monotonic()-t0,1),flush=True)

for k in (2,3,4,13,14,15,16,17,18):
    test(k)
```
