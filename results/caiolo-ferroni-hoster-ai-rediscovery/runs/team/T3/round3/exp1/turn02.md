```python
from functools import cache
from math import comb, factorial
import sympy as sp

m = sp.Symbol("m")
X = sp.Poly(m, m, domain=sp.QQ)

@cache
def gaussian(q, n, e):
    if e < 0 or e > n:
        return 0
    if e == 0 or e == n:
        return 1
    return gaussian(q, n-1, e-1) + q**e * gaussian(q, n-1, e)

def incidence(q, free, ell):
    types = sorted(((d,h,f,j)
                    for d in range(6) for h in range(1 + (d >= 2))
                    for f in range(min(free,5-d)+1)
                    for j in range(min(2,5-d-f)+1)),
                   key=lambda T: T[0]+T[2]+T[3])
    ranks = [d+f+j for d,h,f,j in types] + [6]
    rows = []
    for i,(d,h,f,j) in enumerate(types + [(6,1,free,2)]):
        row = {}
        for s,(e,g,b,v) in enumerate(types[:i]):
            if e > d or b > f or v > j:
                continue
            through = gaussian(q,d-1,e-1) if h and e else 0
            geo = through if g else gaussian(q,d,e)-through
            n = geo*comb(f,b)*(ell if (j,v)==(2,1) else 1)
            if n:
                assert ranks[s] < ranks[i]
                row[s] = n
        rows.append(row)
    return ranks,rows

def theorem49(ranks,rows):
    chains = []
    for row in rows:
        counts = [1]+[0]*31
        for s,n in row.items():
            if ranks[s]:
                bit = 1 << (ranks[s]-1)
                for mask,z in enumerate(chains[s]):
                    counts[mask | bit] += n*z
        chains.append(counts)
    beta = chains[-1].copy()
    for i in range(5):
        for mask in range(32):
            if mask & (1<<i):
                beta[mask] -= beta[mask ^ (1<<i)]
    return tuple(sum(beta[31^S] for S in range(16)
                     if not (S & (S<<1)) and S.bit_count()==j)
                 for j in range(3))

def theorem41(ranks,rows):
    mu,H = [],[]
    for i,row in enumerate(rows):
        mi = [0]*i+[1]
        for s,n in row.items():
            for j,z in enumerate(mu[s]):
                mi[j] -= n*z
        mu.append(mi)
        r = ranks[i]
        p = [(-1)**r*mi[0]] + [0]*max(0,r-1)
        for s in row:
            gap = r-ranks[s]
            weight = (-1)**gap*mi[s]
            for shift in range(1,gap):
                for j,z in enumerate(H[s]):
                    p[j+shift] += weight*z
        H.append(p)
    return H[-1]

def expand_gamma(g):
    return [sum(g[j]*comb(5-2*j,i-j) for j in range(3)
                if 0 <= i-j <= 5-2*j) for i in range(6)]

def verified(q,i,ell):
    r,z = incidence(q,i,ell)
    g = theorem49(r,z)
    assert expand_gamma(g) == theorem41(r,z)
    return g

def newton(samples):
    diffs = []
    while samples:
        diffs.append(samples[0])
        samples = [tuple(y-x for x,y in zip(a,b))
                   for a,b in zip(samples,samples[1:])]
    # Keep even the order-zero term in QQ; Python int/int loses bits here.
    basis = X.one
    polys = [X.zero]*3
    for s,row in enumerate(diffs):
        polys = [P + basis.mul_ground(z) for P,z in zip(polys,row)]
        basis = (basis*(X-s)).mul_ground(sp.Rational(1,s+1))
    return diffs,polys

for q in (11,31,127):
    base = [verified(q,i,2) for i in range(6)]
    slope = [tuple(y-x for x,y in zip(base[i],verified(q,i,3))) for i in range(5)]
    B,(a,b,c) = newton(base)
    U,(u,v,w) = newton(slope)
    def at(i,k):
        return tuple(P.eval(i)+k*Q.eval(i) for P,Q in zip((a,b,c),(u,v,w)))
    assert all(at(i,0)==g for i,g in enumerate(base))
    assert all(at(i,1)==tuple(x+y for x,y in zip(base[i],g)) for i,g in enumerate(slope))
    for i,k in ((5,1),(6,5),(1000,1234)):
        assert at(i,k)==verified(q,i,k+2)
    print("\nq",q,"intercept Newton triples",B,"slope Newton triples",U,sep="\n",flush=True)
    print("gamma power coefficients all strictly positive:",
          all(z>0 for P in (a,b,c,u,v,w) for z in P.all_coeffs()))
    D0,L,A = b*b-4*a*c, 2*b*v-4*(a*w+c*u), v*v-4*u*w
    C = L*L-4*A*D0
    if q==11:
        assert D0.eval(-2)==978707568115455054895809102400
    cuts = {0}
    for name,P in (("D0",D0),("L",L),("A",A),("L^2-4AD0",C)):
        signs = ''.join('+' if z>0 else '-' if z<0 else '0'
                        for z in reversed(P.all_coeffs()))
        roots = P.intervals(inf=0,eps=sp.Rational(1,16))
        print(name,"power signs ascending",signs,"leading",P.LC(),"constant",P.eval(0),
              "nonnegative isolators",roots,flush=True)
        for (lo,hi),mult in roots:
            for endpoint in (lo,hi):
                f = int(sp.floor(endpoint))
                cuts.update((f,f+1))
    cuts = sorted(cuts)
    survivors = []
    for j,i in enumerate(cuts):
        d,l,aa,cc = [P.eval(i) for P in (D0,L,A,C)]
        if d<0 or aa<0 or (aa==0 and l<0) or (aa>0 and l<0 and cc>0):
            survivors.append((i,cuts[j+1]-1 if j+1<len(cuts) else None))
    print("integer m cells needing an integer k test:",survivors,
          "\nH*(m=0,ell=2), ascending:",expand_gamma(base[0]),flush=True)
```
