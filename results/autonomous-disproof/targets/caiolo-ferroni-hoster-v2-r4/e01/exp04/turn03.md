```python
from math import comb, gcd
from operator import sub
from sympy import ZZ, Poly, Symbol, oo
from sympy.polys.euclidtools import dup_discriminant

def families(r, q):
    G, P = [[1]], [[1]]
    S = [[(-1)**i * comb(j-i, i) for i in range(j//2+1)]
         for j in range(r+1)]  # gamma of 1+x+...+x^j
    for n in range(1, r+1):
        row = G[-1] + [0]
        G.append([q**j*row[j] + (row[j-1] if j else 0) for j in range(n+1)])
        d = (n-1)//2
        T = []
        for j in range(1, n):
            v = [0]*(d+1)
            for i, a in enumerate(S[j]):
                for h, c in enumerate(P[n-j]):
                    v[i+h] += (-1)**(j+1)*a*c
            T.append(v)
        T.append([(-1)**(n+1)*c for c in S[n-1]])
        P.append([sum(G[n][j]*T[j-1][i] for j in range(1,n+1))
                  for i in range(d+1)])
    losses = [[sum(G[s][j]*T[j-1][i] for j in range(1,s+1))
               for i in range(d+1)] for s in range(1,r)]
    singles = [[a-v for a,v in zip(P[r],L)] for L in losses]
    right = [a-(q-1)*v+(q-2)*w for a,v,w in zip(P[r],losses[-1],losses[-2])]
    return singles, right

def disc(g):
    h = gcd(*g)
    return int(dup_discriminant([ZZ(a//h) for a in g], ZZ))*h**(2*len(g)-4)

def interpolate(values):
    v, newton, fact = list(values), [], 1
    while any(v):
        a, rem = divmod(v[0], fact)
        assert rem == 0
        newton.append(a)
        fact *= len(newton)
        v = list(map(sub,v[1:],v))
    p = [0]
    for i in reversed(range(len(newton))):
        p = [newton[i]-i*p[0], *[p[j-1]-i*p[j] for j in range(1,len(p))], p[-1]]
    return p[:-1] or [0]

def evaluate(p,t):
    y = 0
    for a in reversed(p):
        y = y*t+a
    return y

X = Symbol("X")
assert disc(families(5,2)[0][2]) == 6469684
for r in (8,9,10,11):
    d = (r-1)//2
    m = 2*d-2
    D = comb(r,2)
    M = m*D
    # By Gaussian degrees and the recurrence, each gamma coefficient has
    # q-degree <= D, including at the pencil endpoint k=q-1.
    cols = [[] for _ in range(r-1+m+1)]
    lead_cols = [[] for _ in range(r)]
    for u in range(M+2):
        gs,B = families(r,2+u)
        A = gs[-1]
        if u == 0:
            counts = [int(Poly.from_list(g, X, domain=ZZ).count_roots(-oo,0))
                      for g in gs]
            assert A == B
        if u <= D:
            for col,g in zip(lead_cols,gs+[B]):
                col.append(g[0])  # leading coefficient of reversed gamma
        p = interpolate([disc([a+b*c for a,c in zip(A,B)]) for b in range(m+1)])
        assert len(p) == m+1 and p[-1] == disc(B)
        for col,val in zip(cols,[disc(g) for g in gs]+p):
            col.append(val)
    rows = [interpolate(col[:-1]) for col in cols]
    assert all(evaluate(row,M+1)==col[-1] for row,col in zip(rows,cols))
    bad = [(i,sum(a<0 for a in row),row[0]<=0) for i,row in enumerate(rows)
           if min(row)<0 or row[0]<=0]
    leads = [interpolate(c) for c in lead_cols]
    print("r",r,"q=2 negative root counts",counts,
          "discriminant degrees (single s=1..r-1; pencil b=0..m)",
          [len(v)-1 for v in rows],
          "failed positivity rows",bad,
          "all reversed leading coefficients positive on q>=2",
          all(min(p)>=0 and p[0]>0 for p in leads),
          "minimum discriminant-row constant",min(v[0] for v in rows),flush=True)
```
