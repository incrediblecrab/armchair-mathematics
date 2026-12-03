```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, gcd
import numpy as np

# Recover the two ORDINARY rows separately on the 7-sector, not just
# their sum. For an adjacency eigenvalue e isolated modulo p, its
# projector prod_{d != e}(A-dI)/(e-d) is p-integral. Its image is a
# direct summand of the vertex permutation lattice, hence p-permutation.
# For g=u*h (u its p-part), its ordinary trace at g is the Brauer
# trace of h on the projector image in the Brauer quotient at <u>.
# Indeed, after splitting the p'-action of h, each h-eigenlattice is
# a permutation lattice on restriction to <u>; only singleton basis
# orbits contribute to the trace of u or survive in the Brauer quotient.
# For the full vertex lattice the quotient has basis Fix(u), and A
# induces exactly the adjacency matrix restricted to those vertices.

k,r,s = 31671,351,-81
def projector(A, e, p):
    I = np.eye(len(A), dtype=np.int64)
    M = I.copy()
    for d in (k,r,s):
        if d != e:
            assert (e-d) % p
            M = (M @ ((A-d*I) % p) * pow((e-d)%p,-1,p)) % p
    assert np.array_equal((M@M)%p,M)
    return M

def invmod(M,p):
    n = len(M)
    T = np.column_stack((M,np.eye(n,dtype=np.int64))) % p
    for i in range(n):
        j = next(j for j in range(i,n) if T[j,i])
        T[[i,j]] = T[[j,i]]
        T[i] = T[i]*pow(int(T[i,i]),-1,p) % p
        factors = T[:,i].copy()
        factors[i] = 0
        T = (T - factors[:,None]*T[i]) % p
    return T[:,n:]

def types(n,m=1):
    if not n:
        yield ()
    for i in range(m,n+1):
        for t in types(n-i,i):
            yield (i,)+t

for p,d,e in [(7,7,r),(5,9,s)]:
    # Earlier fixed graphs: KG(7,2) for the frame 7-subgroup and
    # KG(9,2) for the frame 5-subgroup. Use their actual matrices.
    pairs = list(combinations(range(d),2))
    B = np.array([[int(i in edge) for i in range(d)] for edge in pairs],
                 dtype=np.int64)
    A = (B@B.T==0).astype(np.int64)
    I = np.eye(len(A),dtype=np.int64)
    label_proj = B @ invmod(B.T@B,p) @ B.T % p
    M = projector(A,e,p)
    if p == 7:
        # chi_r on the quotient = pair representation minus labels.
        assert np.array_equal(M,(I-label_proj)%p)
    else:
        # chi_s on the quotient = label representation minus constants.
        J = np.ones_like(A)*pow(len(A)%p,-1,p)
        assert np.array_equal(M,(label_proj-J)%p)

    # These are actual equivariant summands of permutation modules, so
    # their Brauer traces on p'-elements are the indicated differences
    # of integer fixed counts, not merely those differences modulo p.
    # In BOTH sectors the ordinary row pair is therefore
    # (fixed pairs - fixed labels, fixed labels - 1).
    zero = {}
    for t in types(d):
        if any(j%p==0 for j in t):
            continue
        labels = t.count(1)
        f = comb(labels,2)+t.count(2)
        ordinary = (f-labels,labels-1)
        assert 1+sum(ordinary)==f
        if not f:
            zero[t] = ordinary
    print("p =",p, "generator ordinary rows:", (len(pairs)-d,d-1))
    print("zero image types -> exact ordinary rows:",zero)

# On every 7-singular element whose 7-part has no fixed vertices, the
# Brauer quotient is zero, so chi57477=0 and chi249458=-1. This covers
# every remaining 7-singular case: any nontrivial 7-part fixing a
# vertex generates a Sylow subgroup of Fi23, hence is the type above.
print("all other 7-singular columns: ordinary rows (0,-1), pi=0")

# Independent check on the order-13 columns of turns 5-6. In Fix(u)
# each triangle has no internal commuting edges; all cross edges occur.
# The eigenspaces on K_{3,3} are constants, the signed difference of
# the two triples, and the two deleted 3-point representations.
A = np.array([[int(i//3!=j//3) for j in range(6)] for i in range(6)],
             dtype=np.int64)
Mr,Ms = projector(A,r,13),projector(A,s,13)
I = np.eye(6,dtype=np.int64)
J = np.ones_like(A)*pow(6,-1,13)
D = np.array([[int(i//3==j//3) for j in range(6)] for i in range(6)],
             dtype=np.int64)*pow(3,-1,13)
assert np.array_equal(Mr,(I-D)%13) and np.array_equal(Ms,(D-J)%13)
for fixed, fixed_triples in [(6,2),(2,2),(3,2),(0,2)]:
    print("13-sector (fixed vertices, fixed triples) =", (fixed,fixed_triples),
          "ordinary rows:", (fixed-fixed_triples,fixed_triples-1))
```
