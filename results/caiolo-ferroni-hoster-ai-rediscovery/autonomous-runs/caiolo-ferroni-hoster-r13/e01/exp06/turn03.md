```python
from math import comb, prod
from collections import Counter

def weights(R, q):
    P = [1]
    for i in range(1, R+1):
        P.append(P[-1]*(q**i-1))
    D = q**comb(R, 2)*P[R]
    full = (1 << R)-1
    rows = [[[0]*(R+1) for _ in range(R+1)] for _ in range(R//2+1)]
    for S in range(1 << (R-1)):
        if S & (S << 1):
            continue
        row = rows[S.bit_count()]
        U = full ^ S
        row[0][0] += (-1)**U.bit_count()*D
        T = U
        while T:
            ranks = [i+1 for i in range(R) if (T >> i) & 1]
            t, m = ranks[0], ranks[-1]
            den = prod(P[b-a] for a, b in zip([0]+ranks, ranks))
            w, rem = divmod(q**(comb(R,2)-comb(m,2))*P[R], den)
            assert rem == 0
            row[t][m] += (-1)**((U ^ T).bit_count())*w
            T = (T-1) & U
    return D, rows

def disc(g):
    a,b,c = g[:3]
    if len(g) == 3:
        return b*b-4*a*c
    d = g[3]
    return (b*c)**2 + 18*a*b*c*d - 27*(a*d)**2 - 4*a*c**3 - 4*d*b**3

def newton(v):
    v = list(v)
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

def certify(r):
    R = r-1
    e = 2 if r == 6 else 4
    d = e*R
    # q=2+i, N=q^r*(1+j), L=q*(1+h). The polynomial tested
    # is disc(D*L^R*G), with D=q^binom(R,2)*prod_{v=1}^R(q^v-1).
    # A largest-rank-m flag term in a scaled gamma coefficient has
    # q-degree <= R^2-binom(m,2)-m + R+r*m, maximized at m=R.
    dq = e*3*R*(R+1)//2
    columns = [[] for _ in range((d+1)**2)]
    for i in range(dq+1):
        q = 2+i
        Q = [q**v for v in range(r+1)]
        D, rows = weights(R,q)
        Ls = [q*(1+h) for h in range(d+1)]
        powers = [[L**u for u in range(R+1)] for L in Ls]
        layer = []
        for j in range(d+1):
            N = Q[r]*(1+j)
            A = [1]
            for u in range(R):
                A.append(A[-1]*(N-Q[u]))
            # Collapse extensions of a fixed smallest flat before varying L.
            C = []
            for row in rows:
                p = [row[0][0]]
                for t in range(1,R+1):
                    v = row[t][R]
                    for m in range(R-1,t-1,-1):
                        v = row[t][m] + (N-Q[m])*v
                    p.append(v)
                C.append(p)
            vals = []
            for h,(L,pw) in enumerate(zip(Ls,powers)):
                B = 1
                V = [pw[R]]
                for t in range(1,R+1):
                    B *= N-L*Q[t-1]
                    V.append(pw[R]*A[t] - pw[R-t]*B)
                g = [sum(a*b for a,b in zip(p,V)) for p in C]
                vals.append(disc(g))
                if (i,j,h) == (0,1,0):
                    scale = D*pw[R]
                    assert all(v % scale == 0 for v in g)
                    sample = [v//scale for v in g]
                    assert disc(sample) == {
                        6:11926981380196,
                        7:235283656573207400970470845674150625
                    }[r]
            layer.append(newton(vals))
        for h,col in enumerate(zip(*layer)):
            for j,val in enumerate(newton(col)):
                columns[j*(d+1)+h].append(val)
    counts = Counter()
    neg = []
    least_positive = None
    for v,col in enumerate(columns):
        j,h = divmod(v,d+1)
        for i,z in enumerate(newton(col)):
            counts[(z>0)-(z<0)] += 1
            if z > 0 and (least_positive is None or z < least_positive):
                least_positive = z
            if z < 0 and len(neg) < 8:
                neg.append((i,j,h))
    print("rank",r,"degree bounds",(dq,d,d),"Newton coefficient signs",dict(counts),
          "origin",columns[0][0],"least positive",least_positive,
          "first negative indices",neg,flush=True)

for r in (6,7):
    certify(r)
```
