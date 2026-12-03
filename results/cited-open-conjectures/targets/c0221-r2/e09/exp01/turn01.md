```python
from math import factorial, gcd
from functools import reduce
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix as DM

def triples(n):
    return [(i, j, n-i-j) for i in range(n+1) for j in range(n-i+1)]

def inc(v, i, s):
    return tuple(x + (s if j == i else 0) for j, x in enumerate(v))

def block(b):
    def feasible(k, u):
        return (k[0] or u[0] == 0) and (k[1] or u[1] <= 1)
    src = [(k,u) for k in triples(2) for u in triples(b) if feasible(k,u)]
    ix = {x:i for i,x in enumerate(src)}
    def equations(s):
        for a in triples(2-s):
            for h in range(b+1):
                for v in triples(b-h):
                    if feasible(a,v):
                        yield [ix[inc(a,j,s), inc(v,j,h)] for j in range(3)]
    rows = list(equations(1))
    A = DM.from_dod({i:{j:ZZ.one for j in row} for i,row in enumerate(rows)},
                    (len(rows),len(src)), ZZ)
    N = A.nullspace().primitive()[1]
    # Normalize each integer basis vector, retaining the free-coordinate order.
    basis = {}
    for i,row in N.to_dod().items():
        g = reduce(gcd, (abs(int(x)) for x in row.values()))
        basis[i] = {j:ZZ(int(x)//g) for j,x in row.items()}
    N = DM.from_dod(basis, N.shape, ZZ).transpose()
    assert (A*N).is_zero_matrix
    lookup = N.to_dod()
    out = list(equations(2))
    Y = [DM.from_dod({i:lookup.get(row[j],{}) for i,row in enumerate(out)},
                     (len(out),N.shape[1]), ZZ) for j in range(3)]
    return src, A, N, out, Y

def test(b):
    src,A,N,out,(P,Q,S) = block(b)
    R = (P+Q+S).rank()
    d = R+1
    C = max(1,*(abs(int(x)) for Y in (P,Q,S) for x in Y.to_list_flat()))
    T = max(b, factorial(d)*(8*C)**d+1)
    upper = P.hstack(Q,S).rank()
    print("b, A.shape, dim H, order-2m rows, component ranks, R, joint image rank, C, T:",
          b,A.shape,N.shape[1],len(out),[Y.rank() for Y in (P,Q,S)],R,upper,C,T,flush=True)
    ranks = []
    for z in range(1,2*d+2):
        M = P.mul(ZZ((T*z+1)*(z+1))) + Q.mul(ZZ(T*z*(z+1))) + S.mul(ZZ(z*(T*z+1)))
        rank = M.rank()
        ranks.append(rank)
        if rank > R:
            J = list(M.rref()[1][:d])
            sub = M.extract(list(range(M.shape[0])),J)
            I = list(sub.transpose().rref()[1][:d])
            print("JUMP: z, row indices, basis column indices, integer determinant:",
                  z,I,J,M.extract(I,J).det(),flush=True)
            return True
    print("exact ranks on z=1,...,2d+1:",ranks,
          "common harmonic nullity:",N.shape[1]-R,flush=True)
    return False

for b in range(2,11):
    if test(b):
        break
```
