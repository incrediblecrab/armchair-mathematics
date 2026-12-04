```python
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Can the exact rim lower bound be attained for the whole diagonal?
# In the folded graph the top/bottom rim coordinates of spoke i are
# (3i,3i); those of the remaining ladder path are (3i+2,3i+1).
# That path has length h-1. All path interiors are pairwise disjoint.
def paths(t, extra):
    for i, d in enumerate((t-3, t-3, t-2)):
        yield 3*i, 3*i, d
        yield 3*i+2, 3*i+1, t+extra-1

# Give mass p[a,delta] to each independent rim pair (I_u,I_{u+delta})
# for u congruent to a modulo 9. I_u={u,u+2,...,u+2t-2} mod N.
def overlap(s, a, delta, x, y):
    N, t = 9*s, (9*s-1)//2
    def inside(j):
        j %= N
        return j%2 == 0 and j < 2*t
    return sum(inside(x-u) and inside(y-u-delta) for u in range(a,N,9))

def search(s0, extra):
    N, t = 9*s0, (9*s0-1)//2
    cols = [(a,d) for a in range(9) for d in range(1-N,N)]
    E = [[int(a==i) for a,d in cols] for i in range(9)]
    E += [[int((a+d)%9==i) for a,d in cols] for i in range(9)]
    # Equal total mass on the two shift parities lets us lift s -> s+4.
    E += [[int(d%2==0) for a,d in cols]]
    rhs = [1]*18+[F(9,2)]
    A, b = [], []
    for x,y,length in paths(t,extra):
        r = [overlap(s0,a,d,x,y) for a,d in cols]
        if length%2:
            A.append(r); b.append(length//2)
        else:
            A.append([-v for v in r]); b.append(length//2-t)
    sol = linprog([abs(d) for a,d in cols], A_ub=A, b_ub=b,
                  A_eq=E, b_eq=list(map(float,rhs)), bounds=(0,None),
                  method="highs")
    if not sol.success:
        print("no balanced lift found",s0,extra,sol.message,flush=True)
        return
    p = {c:F(float(z)).limit_denominator(10**6)
         for c,z in zip(cols,sol.x) if z>1e-10}
    assert all(v>0 for v in p.values())
    def evaluate(r):
        return sum(r[j]*p[c] for j,c in enumerate(cols) if c in p)
    assert all(evaluate(r)==v for r,v in zip(E,rhs))
    assert all(evaluate(r)<=v for r,v in zip(A,b))
    # For |y-x-delta|<=N, the common positions of two alternating
    # rim intervals of equal parity form a step-2 interval that gains
    # 18 entries when N grows by 36, two of each residue mod 9.
    # For opposite parity the overlap is a wraparound interval of
    # unchanged length, whose endpoints are unchanged modulo 9.
    for s in (s0,s0+4,s0+12):
        tt = (9*s-1)//2
        for x,y,length in paths(tt,extra):
            C = 0
            for (a,d),v in p.items():
                assert abs(y-x-d) <= N
                z = overlap(s,a,d,x,y)
                assert z == (overlap(s0,a,d,x,y)
                             + ((s-s0)//2)*int((y-x-d)%2==0))
                C += v*z
            assert C<=length//2 if length%2 else tt-C<=length//2
    print("exact balanced coloring lift", "s0",s0,"h-t",extra,
          "(residue,shift,mass)",[(a,d,str(z)) for (a,d),z in p.items()],
          flush=True)

for s0 in (1,3):
    for extra in (1,2):
        search(s0,extra)
```
