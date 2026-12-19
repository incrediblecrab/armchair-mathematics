```python
from itertools import product
from collections import Counter
from math import comb

# First compute a full indexed trace coefficient, with no restriction on
# boundary states, block lengths, or multiplicities.
q = 9
I = lambda x,y,z: (x,y,z)
H = lambda x,y,z: (x+2*y+z+1, y+z+2, x+z+4)
def full(J):
    T = [[Counter() for t in range(q)] for s in range(q)]
    for a,x,y,z in product(range(q), repeat=4):
        weight = comb(8,a)*comb(8,x)*comb(8,y)*comb(8,z)
        for c in range(3):
            L = a+x+y+z+c
            u,v,w = J(x+c,y+c,z+c)
            h,i,j = J(0,0,0)
            u,v,w = u+(L-1)*h, v+(L-1)*i, w+(L-1)*j
            if v % q == 0:
                T[-u % q][w % q][L] += weight*comb(2,c)
    return T
A,B = full(I),full(H)
print("q=9, m=n=1, full N_36:",
      sum(v*B[t][s][36-d] for s in range(q) for t in range(q)
          for d,v in A[s][t].items()))
print("isolated block N_0,N_9,N_18,N_27:",
      [A[0][0][d] for d in (0,9,18,27)])

# Uniform sub-transfer for every q=3^a >= 9. Use only boundary residues
# s*q/3,t*q/3 and lengths divisible by q, so affine translations drop out.
# U,V are the inverse linear images mod 3 of -e1,e3, respectively.
# The four ordinary multiplicities are the least residues solving the
# length and sum equations. For c=1 the zeroth multiplicity increases by 2
# without wrapping, and each zero among coordinates 1,2,3 wraps to q-1.
def transfer(U,V):
    cells = []
    for s,t in product(range(3), repeat=2):
        xyz = tuple((s*x+t*y)%3 for x,y in zip(U,V))
        w0 = -sum(xyz)%3
        d = (w0+sum(xyz))//3
        cells.append((1<<d) | (1<<(d+xyz.count(0))))
    return tuple(cells)

def polyprod(a,b):
    v = 0
    while a:
        bit = a & -a
        v |= b << (bit.bit_length()-1)
        a -= bit
    return v

def matprod(A,B):
    return tuple(polyprod(A[3*s],B[t]) |
                 polyprod(A[3*s+1],B[3+t]) |
                 polyprod(A[3*s+2],B[6+t])
                 for s,t in product(range(3),repeat=2))

vec = list(product(range(3),repeat=3))
types = Counter()
rep = {}
for U in vec[1:]:
    line = {tuple(i*x%3 for x in U) for i in range(3)}
    for V in vec:
        if V not in line:
            T = transfer(U,V)
            types[T] += 1
            rep[T] = (U,V)
powers = {}
pump_fail = Counter()
for T,h in types.items():
    T2 = matprod(T,T)
    T3 = matprod(T2,T)
    powers[T] = (None,T,T2,T3)
    bad = tuple(s for s in range(3) if not T3[4*s] & (1<<6))
    pump_fail[bad] += h
print("ordered independent column pairs / distinct transfers:",sum(types.values()),len(types))
print("three-block length-6q loop: failing states -> number of column pairs:",dict(pump_fail))

# If all three-block loops exist at every state, positivity in these six
# base cases extends to arbitrary positive m,n by insertion of loops.
for m,n in product((1,2,3),repeat=2):
    if (m+n)%3 == 0:
        continue
    target = 2*(m+n)
    bad = 0
    first = None
    for T,h in types.items():
        P = powers[T][m]
        for R,j in types.items():
            Q = powers[R][n]
            if not any(polyprod(P[3*s+t],Q[3*t+s]) & (1<<target)
                       for s,t in product(range(3),repeat=2)):
                bad += h*j
                if first is None:
                    first = rep[T],rep[R]
    print("m,n =",m,n,"failed ordered pairs =",bad,"first =",first)
```
