```python
from math import comb, factorial, gcd
from sympy import ZZ, Poly, Symbol, oo
from sympy.polys.euclidtools import dup_discriminant
from operator import sub
from time import monotonic

# Gamma form of the same upper-flat recurrence. S[j] is the gamma
# polynomial of 1+x+...+x^j; the j=r term combines with (-x)^r.
def tails(r, q):
    G = [[1]]
    P = [None]
    S = [[(-1)**i * comb(j-i, i) for i in range(j//2+1)]
         for j in range(r+1)]
    for n in range(1, r+1):
        row = G[-1] + [0]
        G.append([q**j * row[j] + (row[j-1] if j else 0)
                  for j in range(n+1)])
        d = (n-1)//2
        T = []
        for j in range(1, n):
            v = [0]*(d+1)
            for i, a in enumerate(S[j]):
                for h, c in enumerate(P[n-j]):
                    v[i+h] += a*c
            T.append([(-1)**(j+1)*a for a in v])
        T.append([(-1)**(n+1)*a for a in S[n-1]])
        P.append([sum(G[n][j]*T[j-1][i] for j in range(1,n+1))
                  for i in range(d+1)])
    return G,T,P[-1]

def families(r,q):
    G,T,full = tails(r,q)
    def loss(s):
        return [sum(G[s][j]*T[j-1][i] for j in range(1,s+1))
                for i in range(len(full))]
    losses = [loss(s) for s in range(1,r)]
    singles = [[a-v for a,v in zip(full,L)] for L in losses]
    right = [a-(q-1)*v+(q-2)*w
             for a,v,w in zip(full,losses[-1],losses[-2])]
    return singles,right

def disc(g):
    h = gcd(*g)
    assert h and g[0] > 0
    return int(dup_discriminant([ZZ(a//h) for a in g], ZZ))*h**(2*len(g)-4)

def interpolate(values):
    # Recover integer power coefficients from samples at 0,1,...,m.
    v = list(values)
    newton = []
    fact = 1
    while v:
        a, rem = divmod(v[0],fact)
        assert rem == 0
        newton.append(a)
        v = list(map(sub,v[1:],v))
        if not any(v):
            break
        fact *= len(newton)
    p = [newton[-1]]
    for i in reversed(range(len(newton)-1)):
        p = [newton[i]-i*p[0], *[p[j-1]-i*p[j] for j in range(1,len(p))], p[-1]]
    return p

def evaluate(p,t):
    y = 0
    for a in reversed(p):
        y = y*t+a
    return y

X = Symbol("X")
assert disc(families(5,2)[0][2]) == 6469684
start = monotonic()
for r in range(8,15):
    d = (r-1)//2
    m = 2*d-2
    # deg_q gamma_i <= binom(r,2) by induction on the recurrence;
    # the discriminant is homogeneous of degree m, also bounding deg_b.
    M = m*comb(r,2)
    cols = [[] for _ in range((r-1)+(m+1))]
    for u in range(M+2):
        singles,B = families(r,2+u)
        A = singles[-1]
        if u == 0:
            counts = [int(Poly.from_list(g, X, domain=ZZ).count_roots(-oo,0))
                      for g in singles]
            assert A == B
        p = interpolate([disc([a+b*c for a,c in zip(A,B)]) for b in range(m+1)])
        assert len(p) == m+1 and p[-1] == disc(B)
        for col,val in zip(cols,[disc(g) for g in singles]+p):
            col.append(val)
    rows = [interpolate(col[:-1]) for col in cols]
    assert all(evaluate(row,M+1)==col[-1] for row,col in zip(rows,cols))
    bad = [(i,sum(a<0 for a in row),row[0]<=0) for i,row in enumerate(rows)
           if min(row)<0 or row[0]<=0]
    print("r",r,"base negative-root counts",counts,
          "q-2 degrees (singles then pencil b^0,...,b^m)",[len(v)-1 for v in rows],
          "failed coefficient-positivity certificates",bad,
          "min constant",min(v[0] for v in rows),
          "elapsed seconds",int(monotonic()-start),flush=True)
    if bad:
        print("first failed row, first negative coefficients:",
              [(i,a) for i,a in enumerate(rows[bad[0][0]]) if a<0][:3],flush=True)
    if monotonic()-start > 150:
        break
```
