```python
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt, comb
import numpy as np
import sympy as sp

T = 1 << 32
X = sp.Symbol("x")

def evaluate(k, s, kind, a, b=0):
    p = k - s
    S = list(range(2, 2+s))
    L = list(range(2+s, 2+s+p))
    U = list(range(2+s+p, 2+s+2*p))
    N = 2+s+2*p
    adj = [set() for _ in range(N)]
    def edge(i, j):
        adj[i].add(j)
        adj[j].add(i)
    for i in S + L:
        edge(0, i)
    for i in S + U:
        edge(1, i)
    if kind == "shared":
        for i in S[1:a+1]:
            edge(S[0], i)
    else:
        for i in U[:a]:
            edge(L[0], i)
        for i in L[1:b]:
            edge(U[0], i)
    d = list(map(len, adj))

    # Each line-graph edge is counted at its unique common base endpoint.
    terms = Counter()
    for i, nb in enumerate(adj):
        for j, h in combinations(nb, 2):
            terms[(d[i]+d[j]-2)*(d[i]+d[h]-2)] += 1
    rlo = rhi = 0
    for v, m in terms.items():
        w = isqrt(T*T//v)
        rlo += m*w
        rhi += m*(w + (w*w*v != T*T))

    # Equal open neighborhoods give independent twin classes. Differences
    # within a class have Q-eigenvalue d; the quotient carries the rest.
    twins = defaultdict(list)
    for i, nb in enumerate(adj):
        twins[frozenset(nb)].append(i)
    C = list(twins.values())
    B = sp.Matrix([[len(adj[c[0]].intersection(e)) + (d[c[0]] if i == j else 0)
                    for j, e in enumerate(C)] for i, c in enumerate(C)])
    co = list(map(int, B.charpoly(X).all_coeffs()))
    D = len(co)-1
    rep = [(d[c[0]], len(c)-1) for c in C if len(c)>1]

    def above(h):
        # T^D det(((x+h)/T)I-B) is real-rooted, so its sign
        # variations count roots strictly above h/T, even with zero roots.
        signs = []
        for j in range(D, -1, -1):
            v = sum(co[D-i]*comb(i,j)*h**(i-j)*T**(D-i) for i in range(j,D+1))
            if v:
                signs.append(v > 0)
        return sum(i != j for i,j in zip(signs, signs[1:])) + sum(
            m for v,m in rep if T*v > h)

    Q = np.diag(np.array(d, dtype=float))
    for i, nb in enumerate(adj):
        Q[i,list(nb)] = 1
    guess = round(float(np.linalg.eigvalsh(Q)[-2])*T)
    qlo, qhi = guess-2, guess+2
    assert above(qlo) >= 2 and above(qhi) <= 1

    disc = (k+1)**2 - 4*s
    root = isqrt(T*T*disc)
    zlo = ((k+1)*T + root)//2
    zhi = ((k+1)*T + root + (root*root != T*T*disc) + 1)//2
    return dict(par=(k,s,a,b), g=(rlo+T-qhi,rhi+T-qlo),
                preserved=rlo+T-zhi, overtakes=qlo>zhi,
                q2=(qlo,qhi), terms=sorted(terms.items()), poly=co)

for kind in ("shared","private"):
    rows = []
    for k in range(1,11):
        for s in range(k+1):
            if kind == "shared":
                rows.extend(evaluate(k,s,kind,t) for t in range(1,s))
            else:
                rows.extend(evaluate(k,s,kind,a,b)
                            for a in range(1,k-s+1) for b in range(1,a+1))
    near = min(rows, key=lambda x:x["g"][0])
    over = [x for x in rows if x["overtakes"]]
    print(kind, "count",len(rows), "R>z-1",sum(x["preserved"]>0 for x in rows),
          "R>theta",sum(x["g"][0]>0 for x in rows),
          "certified overtakes",len(over), "denominator",T)
    for label,row in [("closest",near)] + ([("first overtake",over[0])] if over else []):
        print(label, row["par"], "gap numerator interval",row["g"],
              "Q2 numerator interval",row["q2"], "R terms",row["terms"],
              "quotient polynomial",sp.factor(sp.Poly.from_list(row["poly"],gens=X).as_expr()))
    print("minimum gap lower numerators by k:",
          [(k,min(x["g"][0] for x in rows if x["par"][0]==k))
           for k in sorted({x["par"][0] for x in rows})])
```
