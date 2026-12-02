```python
from math import prod
from functools import cache

# Theorem 4.9: coefficients of each flag count in (g0,g1,g2,g3).
W = []
for t in range(64):
    row = [0]*4
    for s in range(32):
        if not (s & (s << 1)) and not (s & t):
            row[s.bit_count()] += (-1)**(6-s.bit_count()-t.bit_count())
    W.append(row)

@cache
def weights(q, m):
    # Common positive denominator D = q^15 * product_{j=1}^6 (q^j-1).
    F = [prod(q**j-1 for j in range(1,k+1)) for k in range(7)]
    D = q**15 * F[6]
    groups = {}
    for t, (a,b,c,d) in enumerate(W):
        ranks = [j for j in range(1,7) if t & (1 << (j-1))]
        first, last = (ranks[0],ranks[-1]) if ranks else (0,0)
        den = q**(last*(last-1)//2) * prod(F[j-i] for i,j in zip([0]+ranks,ranks))
        scale, rem = divmod(D, den)
        assert rem == 0
        # Want g0>0, g3>0, -m^3*g(-q/m)>0, g(-q)>0.
        h = (a, d, -a*m**3+b*q*m*m-c*q*q*m+d*q**3,
             a-b*q+c*q*q-d*q**3)
        v = groups.setdefault((first,last), [0]*4)
        for k in range(4):
            v[k] += scale*h[k]
    return D,groups

def signed_values(q,m,z,w):
    # z=q^n, w=q^(n-c).  Polynomial continuation also works at our grid nodes.
    _, groups = weights(q,m)
    zz = [z-q**i for i in range(6)]
    ww = [w-q**i for i in range(6)]
    out = list(groups[0,0])
    for (a,b), v in groups.items():
        if a:
            val = (prod(zz[:a])-prod(ww[:a]))*prod(zz[a:b])
            for k in range(4):
                out[k] += val*v[k]
    return out

def diffs(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return out

# Each of the four scaled expressions is a polynomial in (q,U,V).
# For c=1..5 use V=q^(n-7)-1. For c>=6 use U=q^(c-6)-1,
# V=q^(n-c-1)-1. The degrees in U,V are <=6. In q the degree is
# <=36+6*7+3=81: D/den is polynomial by the Gaussian multinomial
# identity, and each of the <=6 numerator factors has degree <=7.
# Test all Newton forward differences. On nonnegative integer coordinates
# the basis consists of nonnegative binomial coefficients.
for fixed in (True,False):
    qs = [2] if fixed else list(range(3,3+83))
    m = 6 if fixed else 3
    for case in range(1,7):
        nu = 7 if case==6 else 1
        tables = {}
        for q in qs:
            grid = {}
            for u in range(nu):
                for v in range(7):
                    z = q**7*(1+u)*(1+v)
                    w = (q if case==6 else q**(7-case))*(1+v)
                    grid[u,v] = signed_values(q,m,z,w)
            for k in range(4):
                du = [diffs([grid[u,v][k] for u in range(nu)]) for v in range(7)]
                for i in range(nu):
                    for j, val in enumerate(diffs([du[v][i] for v in range(7)])):
                        tables.setdefault((k,i,j),[]).append(val)
        bad = [[] for _ in range(4)]
        positive = [0]*4
        max_qdeg = [-1]*4
        base = [tables[k,0,0][0] for k in range(4)]
        for (k,i,j),seq in tables.items():
            ds = diffs(seq)
            if not fixed:
                assert ds[82]==0
            for ell,value in enumerate(ds):
                if value:
                    max_qdeg[k] = max(max_qdeg[k],ell)
                if value < 0:
                    bad[k].append((ell,i,j))
                positive[k] += value>0
        print("q", "2" if fixed else ">=3", "c",str(case) if case<6 else ">=6",
              "base positive",all(a>0 for a in base),"positive differences",positive,
              "negative counts",[len(a) for a in bad],"first negatives",[a[:1] for a in bad],
              "q degrees",max_qdeg,flush=True)

D,_ = weights(2,6)
print("q=2,n=7,c=1 unscaled signed checks:",
      [a//D for a in signed_values(2,6,2**7,2**6)])
```
