```python
from itertools import product, permutations
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Check a symbolic induction for the sharp palette, with palette mass 1.
# For d=t+1, put delta=d/((2k+1)d+2), eps=2*delta/d, rho=i*eps.
# The odd-girth budget is G=1+2*delta-eps. After i squares, claim:
# for parity p, the largest attainable Pr[X_u xor X_v xor p] is
# >= min(1-(1-p)*delta, H_p-rho), H_p = shortest p-path times delta.
# Check every local inequality by a nonnegative rational linear combination
# of the hypotheses, with exact integer verification (no tolerance).
counts = Counter()
maxden = 1

def certify(rows, target, key):
    global maxden
    A = np.array(rows, dtype=int).T
    res = linprog(np.ones(len(rows)), A_eq=A, b_eq=target,
                  bounds=(0,None), method="highs")
    if not res.success:
        raise AssertionError((key, target.tolist(), res.message))
    f = [Fraction(float(x)).limit_denominator(10000) for x in res.x]
    den = lcm(*(x.denominator for x in f))
    x = np.array([int(a*den) for a in f], dtype=object)
    assert min(x)>=0 and all(A @ x == den*target), key
    maxden = max(maxden,den)
    counts[key[0]] += 1

def simple_cycles(edges):
    out=set()
    n=1+max(max(e) for e in edges)
    for r in range(3,n+1):
        for p in permutations(range(n),r):
            E=[tuple(sorted((p[i-1],p[i]))) for i in range(r)]
            if all(e in edges for e in E):
                out.add(tuple(sorted(edges.index(e) for e in E)))
    return sorted(out)

for square in (False,True):
    joins = [(0,2),(0,3),(1,2),(1,3)] if square else [(0,2)]
    out = (2,3) if square else (1,2)
    edges = [(0,1), *joins, out]
    cycles = simple_cycles(edges)
    one,delta,eps,rho,H,I,J,*L = np.eye(7+len(joins),dtype=int)
    G = one+2*delta-eps
    rnew = rho+eps if square else rho
    for b in product((0,1),repeat=len(edges)):
        odd = [c for c in cycles if sum(b[i] for i in c)%2]
        p,q = b[0],b[-1]
        budgets = [I,*L,J]
        for clipped in (False,True):
            # If H_p is infinite, only the clipped branch is needed.
            rows = [one,delta,one-3*delta,eps,rho,G-one-rnew,H,
                    I-p*delta,J-q*delta,
                    I-(one-(1-p)*delta) if clipped else I-H+rho]
            rows.extend(h-(1 if z else 2)*delta for h,z in zip(L,b[1:-1]))
            for c in odd:
                src = 0 in c
                dst = len(edges)-1 in c
                if src and clipped:
                    continue
                # A cycle using the virtual output traverses a real path of
                # the opposite parity. To witness its maximum disagreement,
                # impose J=max(q*delta,1-H'_{1-q}+rnew).
                rows.append(sum((H if i==0 else budgets[i]) for i in c)
                            -(one+rnew if dst else G))
            for c in odd:
                certify(rows,sum(budgets[i] for i in c)-one,
                        ("square-cycle" if square else "series-cycle", b, clipped, c))
            if square and sum(len(c)==3 for c in odd)==4:
                switch = next(s for s in product((0,1),repeat=4)
                              if all(z==(1^s[u]^s[v]) for z,(u,v) in zip(b,edges)))
                coeff = abs(2-sum(switch))
                certify(rows,sum(budgets)-2*one-coeff*delta,
                        ("square-K4", b, clipped, coeff))

one,delta,eps,rho,H,I,h = np.eye(7,dtype=int)
for cap in (0,1):
    p=1-cap
    for clipped in (False,True):
        rows=[one,delta,one-3*delta,eps,rho,2*delta-eps-rho,
              h-(1 if cap else 2)*delta]
        if clipped:
            rows.append(I-one+(1-p)*delta)
        else:
            rows += [I-H+rho,H+h-one-2*delta+eps]
        certify(rows,I+h-one,("final-cap",cap,clipped))
print("Exact symbolic implications certified:",dict(sorted(counts.items())),
      "largest certificate denominator",maxden)
```
