```python
from collections import Counter
from itertools import product
from math import gcd
from sympy import Matrix, eye, diag
from sympy.matrices.normalforms import smith_normal_form
from sympy import ZZ

A = Matrix([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
I = eye(4)
S = [I-I[:,i]*A[i,:] for i in range(4)]
tau = I[::-1,:]*diag(1,1,2,2)
assert tau*tau == 2*I
W, seen = [I], {tuple(I)}
for w in W:
    for s in S:
        z = s*w
        if tuple(z) not in seen:
            W.append(z)
            seen.add(tuple(z))
assert len(W) == 1152

# Root as a row functional; its coroot as a column of the cocharacter lattice.
cor = {tuple(A[i,:]): I[:,i] for i in range(4)}
todo = list(cor)
for r in todo:
    for s in S:
        v = tuple(Matrix([r])*s)
        h = s*cor[r]
        if v not in cor:
            cor[v] = h
            todo.append(v)
        assert cor[v] == h
assert len(cor) == 48
positive = {r for r in cor if min(Matrix([r])*A.inv()) >= 0}

for d,v,c_expected in [(3,(3,6,4,2),46656),(5,(4,7,5,3),3600)]:
    v = Matrix(v)
    pos = {r for r in positive if (Matrix([r])*v)[0] % d == 0}
    sums = {tuple(x+y for x,y in zip(r,s)) for r,s in product(pos,repeat=2)}
    simple = sorted(pos-sums)
    R = Matrix(simple)
    B = Matrix.hstack(*(cor[r] for r in simple))
    cartan = R*B
    # A Ree transporter fixing t and preserving a positive system of C(t).
    for w in W:
        D = w*tau
        if any(int(a)%d for a in D*v-v):
            continue
        pulled = [tuple(R[i,:]*D) for i in range(R.rows)]
        table = {tuple(k*Matrix([r])):(j,k)
                 for j,r in enumerate(simple) for k in (1,2)}
        if all(r in table for r in pulled):
            break
    else:
        raise ValueError("no positive-system-preserving transporter")
    act = [table[r] for r in pulled]
    print("order",d,"Cartan",cartan.tolist(),"simple coroot columns",B.tolist())
    print("Ree on simple roots (target, scale)",act)
    print("split Frobenius permutation after removing scalar 2:",
          [act[j][0] for j,k in act])
    print("Ree transporter on cocharacters:",D.tolist())
    if d == 3:
        # The simply connected cover has two A2 components. Compute its
        # order-three centers and the kernel of the map to the ambient torus.
        pairs = [(i,j) for i in range(4) for j in range(i+1,4) if cartan[i,j]]
        assert len(pairs) == 2 and abs(B.det()) == 3
        i,j = pairs[0]
        a = I[:,i]-I[:,j]
        liftD = B.inv()*D*B
        assert all(x.is_Integer for x in liftD)
        b = (liftD*a).applyfunc(lambda x:x%3)
        a = a.applyfunc(lambda x:x%3)
        assert not any(b[k] for k in pairs[0]) and any(b)
        assert all(x%3 == 0 for x in liftD*b-a)
        ker = [(u,z) for u,z in product(range(3),repeat=2)
               if all(x%3 == 0 for x in B*(u*a+z*b))]
        print("A2 component pairs:",pairs,"center generators in cover:",
              tuple(a),tuple(b),"central kernel in Ree-paired coordinates:",ker)
        assert ker == [(0,0),(1,2),(2,1)]
        assert 216**2 == c_expected
    else:
        assert len(pos) == 4 and sorted(cartan) == [-2,-1,2,2]
        null = R.nullspace()
        Z = Matrix.hstack(*null)
        from sympy.polys.matrices import DomainMatrix
        # Saturate the rank-two central lattice; determinant on the
        # rational central space is basis-independent.
        action,params = Z.gauss_jordan_solve(D*Z)
        assert params.rows == 0
        print("central torus |T^Ree|, |T^F|:",
              abs((action-eye(2)).det()), abs((action**2-eye(2)).det()))
        sn = smith_normal_form(B,domain=ZZ)
        print("derived coroot elementary divisors:",
              [abs(sn[i,i]) for i in range(B.cols)])
        assert abs((action**2-eye(2)).det())*720 == c_expected
```
