```python
import sympy as s
from itertools import product
from collections import Counter

def adj(n, edges):
    A = s.zeros(n)
    for i, j in edges:
        A[i,j] = A[j,i] = 1
    return A

def path(n):
    return adj(n, ((i,i+1) for i in range(n-1)))

def tensor(A, D):
    return s.kronecker_product(A,s.eye(D.rows)), s.kronecker_product(s.eye(A.rows),D)

def fold(A, orbits):
    def entry(i,j):
        vals = {sum(A[u,v] for u in orbits[i]) for v in orbits[j]}
        assert len(vals) == 1
        return vals.pop()
    return s.Matrix(len(orbits),len(orbits),entry)

def audit(name,G,D,h,hp,v,ds):
    n, P = G.rows, h+hp
    I, O = s.eye(n), s.zeros(n)
    S = s.diag(*ds)
    assert S*G == G.T*S and S*D == D.T*S and G*D == D*G
    a,b = (s.simplify(2*s.cos(s.pi/m)) for m in (h,hp))
    for A,r in [(G,a),(D,b)]:
        assert all(s.simplify(x)==0 for x in A.T*v-r*v)
    assert all(x.is_positive for x in v)

    # Start with previous batch +v, first active batch -v: the
    # actual initial seed has tropical log Y=-v on BOTH colors.
    prev,cur = s.Integer(1),s.Integer(-1)
    word = []
    for t in range(2*P):
        assert cur.is_positive or cur.is_negative
        pos = bool(cur.is_positive)
        word.append("+" if pos else "-")
        prev,cur = cur,s.expand((a if pos else b)*cur-prev)
    assert (prev,cur)==(1,-1) and ''.join(word)==('-'*hp+'+'*h)*2

    # Full matrix derivative on staggered pre-mutation Y-values;
    # verifying just the PF line itself would not certify a seed period.
    def transfer(A):
        return A.T.row_join(-I).col_join(I.row_join(O))
    H, K = transfer(G)**h, transfer(D)**hp
    for M in [H,K]:
        assert M[:n,n:]==O and M[n:,:n]==O and M[:n,:n]==M[n:,n:]
        assert M*M==s.eye(2*n)
    assert H*K==K*H and (H*K)**2==s.eye(2*n)

    # All integral diagonal rescalings below conjugate the tropical
    # Y-mutation maps. Try to write unit counting weight as an exact
    # convex combination of their inverse symmetrizer weights.
    primes = sorted(set(p for d in ds for p in s.factorint(d)))
    mix = s.zeros(n,1)
    scalings = []
    for bits in product([0,1],repeat=len(primes)):
        prob = s.prod(s.Rational(1 if bit else p,p+1) for p,bit in zip(primes,bits))
        scales = [s.prod(p**((s.factorint(d).get(p,0)+bit)//2)
                         for p,bit in zip(primes,bits)) for d in ds]
        U = s.diag(*scales)
        ds1 = [s.Rational(d,u*u) for d,u in zip(ds,scales)]
        S1 = s.diag(*ds1)
        for A in [G,D]:
            A1 = U*A*U.inv()
            assert all(x.is_Integer for x in A1) and S1*A1==A1.T*S1
        mix += prob*s.Matrix([1/d for d in ds1])
        scalings.append((tuple(scales),str(prob)))
    assert mix==s.ones(n,1)
    print(name, "reference", ''.join(word[:P]), "full derivative=I",
          "unit weight mixture",scalings,flush=True)

r2,r3 = s.sqrt(2),s.sqrt(3)
G = adj(9, [(0,1),(1,2),(2,3),(3,4),(5,6),(5,7),(5,8)])
D = adj(9, [(0,6),(4,6),(1,5),(3,5),(2,7),(2,8)])
audit("mixed A5/D4:3A3",G,D,6,4,s.Matrix([1,r3,2,r3,1,s.sqrt(6),r2,r2,r2]),[1]*9)

A=path(3)
audit("equal-h A3 twist",s.diag(A,A),s.zeros(3).row_join(A).col_join(A.row_join(s.zeros(3))),
      4,4,s.Matrix([1,r2,1]*2),[1]*6)

G,D=tensor(path(3),path(5))
o=[sorted({i,14-i}) for i in range(8)]
v=s.kronecker_product(s.Matrix([1,r2,1]),s.Matrix([1,r3,2,r3,1]))
audit("diagonal fold",fold(G,o),fold(D,o),4,6,s.Matrix([v[I[0]] for I in o]),
      [2//len(I) for I in o])

G,D=tensor(s.Matrix([[0,3],[1,0]]),s.Matrix([[0,2],[1,0]]))
audit("G2 x B2",G,D,6,4,s.kronecker_product(s.Matrix([1,r3]),s.Matrix([1,r2])),[1,2,3,6])
```
