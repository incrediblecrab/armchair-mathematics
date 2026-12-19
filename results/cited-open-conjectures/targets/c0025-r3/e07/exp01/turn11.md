```python
from collections import Counter, deque
from fractions import Fraction as F
from math import gcd
from sympy import Matrix, eye

# Compute another sector of the SAME permutation character. Use the
# standard Fischer 3A local structure: for u the product of two
# noncommuting vertices, C_G(u) has shape (3 x P(Omega_8^+(3))):3.
# Its 3240 fixed vertices are the three triality-related sets of 1080
# nonsingular lines of a specified norm. The outer 3 cycles these sets.
# Check the local orders against the graph's count of noncommuting pairs.
G = 2**21*3**16*5**2*7**3*11*13*17*23*29
L = 3**12*(3**4-1)**2*(3**2-1)*(3**6-1)//4
n, k = 306936, 31671
assert F(G,18*L) == F(n*(n-k-1),6)
assert (3**7-3**3)//2 == 1080

# For g whose 3-part generates <u>, its 3'-part acts on Fix(u)
# through an element of L. All such elements of L are semisimple.
# In each 8-dimensional module, the +1 and -1 eigenspaces are
# nondegenerate of even dimensions (det=1 and other eigenvalues
# pair by inversion). Any such space of positive dimension represents
# both nonzero norms over F3. Thus pi(g)=0 iff none of the 24 weights
# of the three minuscule modules evaluates to +1 or -1. This test is
# unchanged by the central quotient from Spin to L.

Cartan = Matrix([[2,-1,0,0],[-1,2,-1,-1],
                 [0,-1,2,0],[0,-1,0,2]])
S = []
for i in range(4):
    s = eye(4)
    s[i,:] -= Cartan[i,:]
    S.append(s)

key = lambda m: tuple(map(int,m))
W = {key(eye(4)):eye(4)}
q = deque(W.values())
while q:
    w = q.popleft()
    for s in S:
        z = w*s
        if key(z) not in W:
            W[key(z)] = z
            q.append(z)
assert len(W)==192

weights = [set(key(eye(4)[i,:]*w) for w in W.values()) for i in (0,2,3)]
roots = set(key(Cartan[0,:]*w) for w in W.values())
assert [len(z) for z in weights]==[8,8,8] and len(roots)==24
weights = set.union(*weights)
assert len(weights)==24

# For a rational torus of Weyl type w, enumerate exactly
# (3w-I)^(-1) Z^4 / Z^4 in the simple-coroot basis of Spin.
# The usual torus sum counts semisimple parts WITH their unipotent
# parts. To count just the 3'-element, divide each contribution by
# 3^|Phi(t)|, the number of unipotents in its connected centralizer.
def torus(w):
    M = 3*w-eye(4)
    D = abs(int(M.det()))
    A = D*M.inv()
    steps = [tuple(int(x)%D for x in A[:,i]) for i in range(4)]
    seen = {(0,)*4}
    todo = list(seen)
    while todo:
        t = todo.pop()
        for a in steps:
            b = tuple((x+y)%D for x,y in zip(t,a))
            if b not in seen:
                seen.add(b)
                todo.append(b)
    assert len(seen)==D
    return D,seen

remaining = set(W)
mass = Counter()
allparts = semisimple = F(0)
ntypes = 0
while remaining:
    w = W[next(iter(remaining))]
    cl = {key(w)}
    queue = [w]
    while queue:
        z = queue.pop()
        for s in S:
            h = s*z*s
            if key(h) not in cl:
                cl.add(key(h))
                queue.append(h)
    remaining -= cl
    ntypes += 1
    D,T = torus(w)
    base = F(len(cl),len(W)*D)
    for t in T:
        def ev(a):
            return sum(x*y for x,y in zip(a,t)) % D
        rv = [ev(a) for a in roots]
        term = base / 3**rv.count(0)
        allparts += base
        semisimple += term
        if all((2*ev(a)) % D != 0 for a in weights):
            # Order in the central quotient, detected by the roots.
            order = D//gcd(D,*rv)
            mass[order] += term

assert allparts==1 and semisimple < 1
print("Weyl types:",ntypes,"3'-mass in L:",semisimple)
print("zero mass in L by projective order:",dict(sorted(mass.items())))

# Each conjugate U has 2 lifts with 3-part generating U for each
# 3'-element of L. The normalizer has order 18|L|. Hence the global
# mass is 1/9 times the L-mass. Group by order before combining
# sectors, to avoid double counting earlier 5-, 7- and 13-results.
global_mass = {3*m:x/9 for m,x in sorted(mass.items())}
print("3A-sector zero mass in Fi24' by order:",global_mass)
disjoint = sum(x for m,x in global_mass.items() if gcd(m,5*7*11*13*17*23*29)==1)
old = F(5474,37323)+F(1,63)+F(77,1296)
print("3A-sector total:",sum(global_mass.values()),
      "guaranteed disjoint increment:",disjoint)
print("combined lower bound:",old+disjoint,
      "signed excess over 89/325:",old+disjoint-F(89,325))
```
