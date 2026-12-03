```python
from math import comb
from sympy import ZZ, SparseMatrix, Matrix
from sympy.polys.matrices import DomainMatrix
from sympy.polys.rings import ring

R, q = ring("q", ZZ)

def simplex(d):
    return [(i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)]

def shift(u, i, h):
    return tuple(x + (h if j == i else 0) for j, x in enumerate(u))

def test(m, r, b):
    assert 1 <= b <= min(r) <= max(r) < m
    U = simplex(b)
    cols = [(a, u) for a in simplex(2) for u in U]
    idx = {x: j for j, x in enumerate(cols)}
    p = [1 + x*q for x in r]
    d = [1 + (m+x)*q for x in r]
    cyc = [(0,1,2), (1,2,0), (2,0,1)]

    # t_i = (prod d_j)c_i; a common scaling of the order-2m row.
    t = [d[(i+1)%3]*d[(i+2)%3] for i in range(3)]
    A = [t[(k+1)%3] + t[(k+2)%3] for k in range(3)]
    J = A[0]*A[1]*A[2]
    C = sum(t)
    params = [(0, (1,0,-1)), (0, (0,1,-1)), (1, (0,0,-b*C))]

    # Three proposed lifts in the ORIGINAL divided-power basis over ZZ[q].
    # J clears edge denominators; (prod p_i d_i) clears the gauge denominators.
    lifts = {}
    for u in U:
        S = [[R.zero for _ in params] for _ in range(3)]
        for i,j,k in cyc:
            E = [g*J*u[j] + A[i]*A[j]*(g*t[i]*u[k]+v[k])
                 for g,v in params]
            a = shift(shift((0,0,0), i, 1), j, 1)
            lifts[a,u] = [p[k]*d[0]*d[1]*d[2]*x for x in E]
            for z,x in enumerate(E):
                S[i][z] -= x
                S[j][z] -= x
        for i,j,k in cyc:
            lifts[shift((0,0,0),i,2),u] = [
                p[j]*p[k]*d[j]*d[k]*x for x in S[i]]
    assert Matrix([[int(f.get((0,), 0)) for f in lifts[key]]
                   for key in cols]).rank() == 3

    rows = []
    order1_end = order2_h0_end = None
    for s in (1,2):
        for h in range(b+1):
            for a in simplex(2-s):
                for v in simplex(b-h):
                    # From (1.4): first differentiate, then apply the Euler factor.
                    entries = [(shift(a,i,s), shift(v,i,h)) for i in range(3)]
                    weights = [1 + q*(r[i]+m*a[i]) for i in range(3)]
                    for z in range(3):
                        assert not sum(weights[i]*lifts[key][z]
                                       for i,key in enumerate(entries))
                    rows.append([idx[key] for key in entries])
            if s == 2 and h == 0:
                order2_h0_end = len(rows)
        if s == 1:
            order1_end = len(rows)

    def classical_nullity(end):
        A0 = SparseMatrix(end, len(cols),
                          {(i,j): 1 for i,row in enumerate(rows[:end]) for j in row})
        return len(cols) - DomainMatrix.from_Matrix(A0).rank()

    nulls = tuple(classical_nullity(end)
                  for end in (order1_end, order2_h0_end, len(rows)))
    assert nulls == (3*b+4, 4, 3)
    assert (len(rows), len(cols)) == (4*comb(b+3,3), 6*comb(b+2,2))
    print(f"m={m} r={r} b={b}: {len(rows)}x{len(cols)}, "
          f"classical staged nullities={nulls}, formal nullity=3")

for case in [(2,(1,1,1),1), (1001,(1,500,1000),1), (7,(2,2,6),2),
             (13,(3,6,12),3), (17,(4,8,16),4), (25,(6,12,24),6),
             (33,(8,16,32),8)]:
    test(*case)
```
