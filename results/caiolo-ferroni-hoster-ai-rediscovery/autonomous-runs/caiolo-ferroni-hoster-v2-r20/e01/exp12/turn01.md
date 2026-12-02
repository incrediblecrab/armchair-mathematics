```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

# The symbolic variable is q-9, so coefficient signs can certify every q >= 9.
R, z = ring("z", ZZ)
one, zero = R.one, R.zero
orders = (3*one, 9+z)

def rank(P):
    h,a,b,c,d = P
    return h+a+2*b+c+2*d

profiles = sorted((P for P in product(range(2), range(7), range(4),
                                        range(7), range(4)) if rank(P) <= 6),
                  key=rank)

@cache
def local(kind, h, k, a, b):
    # Upper hub bit h, lower bit k; a,b upper branches of excess ranks 1,2.
    v = orders[kind]
    if h == 0:
        point, line, same = one, v, one
    elif k == 0:
        point, line, same = v-1, v*v-1, v*v-1
    else:
        point, line, same = one, v+1, one
    res = {(0,0): one}
    for y,w in [(point,zero)]*a + [(line,same)]*b:
        nxt = dict(res)
        for (i,j), t in res.items():
            nxt[i+1,j] = nxt.get((i+1,j),zero) + y*t
            if w:
                nxt[i,j+1] = nxt.get((i,j+1),zero) + w*t
        res = nxt
    return res

F = {}
# Rows of the gamma cubic in the binom(m,i) binom(n,j) basis.
B = {}
for P in profiles:
    h,a,b,c,d = P
    r = rank(P)
    if r == 0:
        F[P] = [one]
    else:
        f = [zero]*(r+1)
        for k in range(h+1):
            for (A,D), u in local(0,h,k,a,b).items():
                for (C,E), v in local(1,h,k,c,d).items():
                    U = (k,A,D,C,E)
                    if U == P:
                        continue
                    gap = r-rank(U)
                    assert gap > 0
                    weight = (-1)**(gap+1)*u*v
                    for j, t in enumerate(F[U]):
                        wt = weight*t
                        for l in range(gap+1):
                            f[j+l] = f[j+l] + wt
        assert f == f[::-1]
        F[P] = f

    # Combine Propositions 4.6 and 4.7 at the truncated top:
    # each proper U contributes (-1)^(gap+1) [gap]_x F(U).
    i,j = a+b,c+d
    u,v = orders
    mult = comb(i,b)*comb(j,d)
    mult *= ((u+1)**a*(v+1)**c if h else (u*u-1)**i*(v*v-1)**j)
    gap = 7-r
    coeff = [zero]*7
    for l,t in enumerate(F[P]):
        wt = (-1)**(gap+1)*mult*t
        for e in range(gap):
            coeff[l+e] = coeff[l+e] + wt
    assert coeff == coeff[::-1]
    g = []
    for l in range(4):
        g.append(coeff[l]-sum(comb(6-2*e,l-e)*g[e] for e in range(l)))
    row = B.setdefault((i,j), [zero]*4)
    for e in range(4):
        row[e] = row[e] + g[e]

# Independent check of gamma_0 from the reduced characteristic polynomial
# of the parallel connection before truncation.
for (i,j), row in B.items():
    expected = zero
    for t in range(i+1):
        w = 6-i-j-t
        if 0 <= w <= j:
            v = orders[1]
            expected += (comb(i,t)*8**(i-t)*16**t*comb(j,w)
                         *(v*v-1)**(j-w)*((v-1)**2*(v+1))**w)
    assert row[0] == expected, (i,j)

rows = {}
for (i,j), polys in B.items():
    for k in sorted({k for p in polys for k, in p}):
        rows[i,j,k] = tuple(int(p.get((k,),0)) for p in polys)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def cubic_at(g,t):
    a,b = t.numerator,t.denominator
    return ((g[3]*a+g[2]*b)*a+g[1]*b*b)*a+g[0]*b**3

cases = list(range(1,11)) + [20,100,10000]
exps = list(range(2,9)) + [12,25,100]
tested = 0
worst = None
for s in exps:
    q = 3**s
    weights = defaultdict(lambda: [0]*4)
    for (i,j,k), g in rows.items():
        w = (q-9)**k
        for e in range(4):
            weights[i,j][e] += w*g[e]
    for m,n in product(cases,repeat=2):
        if m+n < 4:
            continue
        g = [0]*4
        for (i,j), v in weights.items():
            w = comb(m,i)*comb(n,j)
            for e in range(4):
                g[e] += w*v[e]
        D = disc(g)
        tested += 1
        if (m,n,s) in [(1,3,2),(2,2,2),(3,1,2)]:
            print("sample (m,n,s), gamma ascending, discriminant:", (m,n,s),g,D)
        if D < 0:
            print("COUNTEREXAMPLE:", (m,n,s),g,D)
            raise SystemExit
        metric = Fraction(D,(g[1]*g[2])**2)
        if worst is None or metric < worst[0]:
            worst = (metric,(m,n,s))
print("numeric tests:",tested,"minimum D/(gamma1*gamma2)^2 at",worst[1],
      "approximately",float(worst[0]))
print("proper profiles:",len(profiles),"nonzero symbolic rows:",len(rows),
      "maximum q-9 degree:",max(k for i,j,k in rows))

# Cover all admissible integer pairs by three translated quadrants.
# Vandermonde shifts to the nonnegative basis
# binom(m-m0,I) binom(n-n0,J) (q-9)^k.
def shifted(m0,n0):
    out = defaultdict(lambda: [0]*4)
    for (i,j,k), g in rows.items():
        for I in range(max(0,i-m0),i+1):
            for J in range(max(0,j-n0),j+1):
                w = comb(m0,i-I)*comb(n0,j-J)
                v = out[I,J,k]
                for e in range(4):
                    v[e] += w*g[e]
    return {key:v for key,v in out.items() if any(v)}

cuts = sorted({Fraction(-a,b) for a in range(1,41) for b in range(1,41)},
              key=lambda t:(abs(t.numerator)+t.denominator,t.denominator))
for base in [(1,3),(2,2),(3,1)]:
    A = shifted(*base)
    const = A[0,0,0]
    pos = [t for t in cuts if cubic_at(const,t)>0 and
           all(cubic_at(g,t)>=0 for g in A.values())]
    neg = [t for t in cuts if cubic_at(const,t)<0 and
           all(cubic_at(g,t)<=0 for g in A.values())]
    pair = next(((p,n) for p in pos for n in neg if p<n), None)
    if pair:
        p,n = pair
        columns = [(v[3],cubic_at(v,p),-cubic_at(v,n),v[0]) for v in A.values()]
        print("quadrant",base,"cuts",str(p),str(n),"row count",len(A),
              "four column minima",list(map(min,zip(*columns))),
              "four constant entries",(const[3],cubic_at(const,p),-cubic_at(const,n),const[0]))
    else:
        print("quadrant",base,"no common sign pair; positive cuts",list(map(str,pos[:5])),
              "negative cuts",list(map(str,neg[:5])))
```
