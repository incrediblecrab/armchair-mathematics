```python
from itertools import product
from math import gcd
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import Matrix, integer_nthroot

M = ((3,-2,1), (1,3,-2), (-2,1,3))  # columns
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def cof(B):
    a,b,c = B
    return cross(b,c),cross(c,a),cross(a,b)
def det(B):
    return sum(x*y for x,y in zip(B[0],cross(B[1],B[2])))
def norm(x):
    return sum(map(abs,x))
def box(B):
    w = min(B,key=norm)
    U = best = norm(w)
    D = abs(det(B))
    h = tuple(U*max(map(abs,c))//D for c in cof(B))
    for i,j,k in product(*(range(-d,d+1) for d in h)):
        if (i,j,k) <= (0,0,0):
            continue
        x = tuple(i*a+j*b+k*c for a,b,c in zip(*B))
        l = norm(x)
        if l < best:
            best,w = l,x
    return best,(B,U,h,w)

def primal_table(N,s):
    # Minkowski packing: lambda <= 6s. A coefficient z_i of M^{-1}x
    # then has |z_i| <= 11*6s/38. Sieve all equally short or shorter
    # vectors into every normalized character (1,u,v) killing them.
    U = 6*s
    H = U*max(max(map(abs,c)) for c in cof(M))//38
    lines = {}
    for a,b,c in product(range(-H,H+1),repeat=3):
        if (a,b,c) <= (0,0,0):
            continue
        l = abs(3*a+b-2*c)+abs(-2*a+3*b+c)+abs(a-2*b+3*c)
        if l >= U:
            continue
        g = gcd(gcd(b,c),N)
        if a % g:
            continue
        t = N//g
        assert t > 1
        a1,b1,c1 = a//g,b//g,c//g
        if c1 % 2:
            inv = pow(c1,-1,t)
            key = t,0,(-b1*inv)%t,(-a1*inv)%t
        else:
            inv = pow(b1,-1,t)
            key = t,1,(-c1*inv)%t,(-a1*inv)%t
        lines[key] = min(lines.get(key,U),l)
    P = np.full((N,N),U,dtype=np.uint8)
    I = np.arange(N,dtype=np.intp)
    for (t,swap,m,b),l in sorted(lines.items(),key=lambda item:-item[1]):
        Q = P.T if swap else P
        J = (m*I+b) % t
        for offset in range(0,N,t):
            Q[I,J+offset] = l
    return P

def orbit_rep(N,u,v):
    # M commutes with cyclic coordinate rotation. At least one pivot
    # is odd, so every orbit meets the first chart.
    pairs = [(u,v)]
    if u%2:
        t = pow(u,-1,N)
        pairs.append((v*t%N,t))
    if v%2:
        t = pow(v,-1,N)
        pairs.append((t,u*t%N))
    return (u,v) == min(pairs)

def scan(N,s):
    D = 38*N
    P = primal_table(N,s)
    # Packing on the scaled dual gives 19*b^3 <= 108*D^2.
    bmax = int(integer_nthroot(108*D**2//19,3)[0])
    best = checked = winners = at3 = above3 = 0
    record = None
    for a in range(6*s,0,-1):
        if a*bmax < min(best,3*D):
            break
        for ui,vi in zip(*np.nonzero(P==a)):
            u,v = int(ui),int(vi)
            if not orbit_rep(N,u,v):
                continue
            A = (tuple(N*x for x in M[0]),
                 tuple(y-u*x for x,y in zip(M[0],M[1])),
                 tuple(z-v*x for x,z in zip(M[0],M[2])))
            R = tuple(tuple(map(int,row)) for row in Matrix(A).lll().tolist())
            assert abs(det(R)) == D
            b,dualcert = box(cof(R))
            assert b <= bmax
            score = a*b
            mult = 1 if (u,v)==(1,1) else 3
            checked += 1
            at3 += mult*(score==3*D)
            above3 += mult*(score>3*D)
            if score >= best:
                if score > best:
                    best,winners = score,0
                    a2,pcert = box(R)
                    assert a2 == a
                    record = dict(q=(1,u,v), A_columns=A, primal=a, scaled_dual=b,
                                  primal_box=pcert, scaled_dual_box=dualcert)
                winners += mult
    print(dict(N=N, total_kernels=7*N*N//4, dual_box_orbits=checked,
               maximum=str(Fraction(best,D)), numerator=best, threshold=3*D,
               maximizers=winners, at_3=at3, above_3=above3),flush=True)
    print(record,flush=True)
    return Fraction(best,D)

assert det(M)==38
assert scan(8,2)==Fraction(365,152)
for s in (8,16):
    scan(s**3,s)
```
