```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Work in the realization's P^3: the four coordinate planes of the flat
# lattice correspond to four coordinate POINTS to be blown up.
def norm(x):
    y = tuple(i % 3 for i in x)
    lead = next(i for i in y if i)
    return tuple(i * lead % 3 for i in y)  # 1 and 2 are self-inverse

P = sorted({norm(x) for x in product(range(3), repeat=4) if any(x)})
idx = {p:i for i,p in enumerate(P)}
coord = [idx[tuple(int(i == j) for j in range(4))] for i in range(4)]
lines = set()
for i,j in combinations(range(40),2):
    x,y = P[i],P[j]
    k = idx[norm([a+b for a,b in zip(x,y)])]
    l = idx[norm([a-b for a,b in zip(x,y)])]
    lines.add(tuple(sorted((i,j,k,l))))
I = np.array([[p in L for p in range(40)] for L in sorted(lines)], dtype=np.int64)
assert I.shape == (130,40) and np.all(I.sum(0)==13) and np.all(I.sum(1)==4)

# Independent threefold HRR via adjunction to the generating surfaces.
# For S = H, E_point, E_line, their S^3 are 1,1,6; K.S^2 are -4,2,2.
# Each is rational, so (K^2+c2).S = 12 chi(O_S) - 2 S^3 - 3 K.S^2.
C = tuple(12-2*x-3*y for x,y in zip((1,1,6),(-4,2,2)))
assert C == (22,4,-6)
def hrr(a,b,c):
    B = I @ b
    # Restrict D to a general plane, a point exceptional plane blown up
    # in 13 points, and a line exceptional P^1 x P^1, respectively.
    d2h = a*a - c@c
    d2p = b*b - I.T@(c*c)
    d2l = 2*c*(a-B+3*c)  # line normal bundle before blowup: O(-3)^2
    V = int(a*d2h - b@d2p - c@d2l)
    KD2 = int(-4*d2h + 2*d2p.sum() + d2l.sum())
    CD = int(C[0]*a - C[1]*b.sum() - C[2]*c.sum())
    num = 2*V + 3*KD2 + CD - 12
    assert num % 12 == 0
    return V,KD2,CD,num//12

def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6
bench = {(1,0,0,0,0,0,0), (0,1,1,1,1,-1,0),
         (1,-1,0,0,0,1,0), (1,-1,0,0,1,1,0)}
stats = Counter()
for u in range(3):
    for v in combinations_with_replacement(range(-2,3),4):
        vv = np.array(v)
        c = u + I[:,coord] @ vv
        for s,t in product(range(-2,3), repeat=2):
            p = (u,*v,s,t)
            a = 13*u + 4*sum(v) + 4*s + t
            b = np.full(40,4*u+sum(v)+s,dtype=np.int64)
            b[coord] += 3*vv
            V,KD2,CD,Q = hrr(a,b,c)
            B = I@b
            assert V == a**3-(b**3).sum()-(3*(a-B)*c*c+6*c**3).sum()
            assert Q == c3(a-1)-c3(b).sum()+((1-a+B)*c2(c)-6*c3(c+1)).sum()
            stats['HRR agrees'] += 1
            q = np.maximum(0,-vv)
            k = max(0,-s)
            nef = min(u-q.sum(), min(vv+q-k), s+k-q.sum(), t) >= 0
            if nef:
                stats['nef'] += 1
                if V == 0 or p in bench:
                    print("parameters",p,"(V,KD^2,(K^2+c2)D,Q)",(V,KD2,CD,Q))
                if V > 0 and Q < 0:
                    stats['counterexample'] += 1
print(dict(stats))
```
