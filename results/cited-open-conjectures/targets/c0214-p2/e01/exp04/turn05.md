```python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, lcm
import sympy as sp

# Closed form suggested by differentiating the free-source pair kernel.
@cache
def beta(u, v):
    return Q(1, u * comb(u+v-1, v-1))

def cofactors(L, M):
    r, s = len(L), len(M)
    h = [0]*(r-1) + [1]
    for i in range(r-2, 0, -1):
        for j in range(i+1, r):
            k, y = j-i, L[j]
            if i <= s:
                x = M[i-1]
                v = comb(y-x+k, k) if y >= x else 0
            else:
                v = comb(y-1+k,k) + comb(y-2+k,k-1)
            h[i] -= v*h[j]
    return [(-1)**(r-1-j)*h[j] for j in range(1,r)]

def formula(L, M):
    p, r = L[0], len(L)
    C = cofactors(L,M)
    assert min(C) >= 0
    return Q(1,r*comb(p,r)) + sum(
        c * (p-y-2*j)*beta(p-j,y+j)/(p+y)
        for j,(y,c) in enumerate(zip(L[1:],C),1))

# Independent positive-t interpolation: all bins here count reachable
# paths; there is no beta function, reciprocity, or coefficient ansatz.
def direct(L, Ms):
    r, s = len(L), len(Ms[0])
    q = r-s
    ns = {M:sum(L)-sum(M) for M in Ms}
    N = max(ns.values())
    A = [[0]*r for _ in L]
    pref = [0]*r
    J = list(combinations(range(r),s))
    masks = [(1<<r)-1-sum(1<<j for j in js) for js in J]
    signs = [(-1)**(sum(js)-s*(s-1)//2) for js in J]
    V = {M:[] for M in Ms}
    for k in range(N+q):
        t = k-q+1
        if t >= 1:
            @cache
            def pf(mask):
                if not mask: return 1
                u = mask & -mask
                i = u.bit_length()-1
                rest = bits = mask^u
                z,sg = 0,1
                while bits:
                    v = bits & -bits
                    z += sg*A[i][v.bit_length()-1]*pf(rest^v)
                    sg = -sg
                    bits ^= v
                return z
            W = [sg*pf(mask) for sg,mask in zip(signs,masks)]
            pf.cache_clear()
            for M in Ms:
                if t>ns[M]: continue
                rows = [[comb(y-x+t+j-i-1,y-x)
                         if y>=x and t+j-i-1>=0 else 0
                         for j,y in enumerate(L)] for i,x in enumerate(M)]
                if s==1:
                    n = sum(w*rows[0][j] for (j,),w in zip(J,W))
                else:
                    f,g = rows
                    n = sum(w*(f[i]*g[j]-f[j]*g[i]) for (i,j),w in zip(J,W))
                V[M].append(n)
        row = [comb(y-1+k+j+1-r,y-1) if k+j+1>=r else 0
               for j,y in enumerate(L)]
        for i,j in combinations(range(r),2):
            A[i][j] += row[i]*pref[j]-pref[i]*row[j]
        pref = [x+y for x,y in zip(row,pref)]
    for M,vs in V.items():
        n = ns[M]
        assert vs[0] == 1 and len(vs)==n
        z = sum(Q((-1)**(i-1)*comb(n,i)*v,i) for i,v in enumerate(vs,1))
        assert z == formula(L,M),(L,M,z,formula(L,M))
    return len(V)

tested = 0
for r,hi in [(4,9),(6,6),(8,4),(10,3),(12,2)]:
    for a in range(2,hi+1):
        L = tuple(i*a for i in range(r,0,-1))
        tested += direct(L,list(product(range(L[3]+1,L[2]+1),
                                         range((L[4] if r>4 else 0)+1,L[3]+1))))
for m in range(1,10):
    L = tuple(i*m for i in range(5,0,-1))
    tested += direct(L,[(k,) for k in range(3*m+1,4*m+1)])
for b in range(2,12):
    for gap in (6,7,8,17):
        L = (b+gap+1,b+gap,b+4,b+2,b)
        tested += direct(L,[(m,) for m in range(2,b+1)])
print("beta/cofactor formula agrees with full-degree positive-t interpolation:",tested,"shapes")
for L,M in [((8,6,4,2),(3,1)),((12,9,6,3),(6,3)),((9,8,6,4,2),(2,))]:
    print("example",L,M,"C",cofactors(L,M),"linear",formula(L,M))

# For L=(p,p-1,b+4,b+2,b), derive C1's dependence on m.
b,m,x = sp.symbols("b m x")
def ch(z,k):
    return sp.prod(z-i for i in range(k))/factorial(k)
c2 = (b+2)*(b+3)/2
c1 = (b+5-m)*c2 - ch(b+4-m,2)*(b+1) + ch(b+3-m,3)
cmax = 2*(b+2)**2 + (b+1)*b*(b-1)/6
assert sp.expand(c1 - (cmax-(m-2)-ch(m,3)))==0
print("C1(b,m) = C1(b,2) - (m-2) - binom(m,3); C1(b,2) =",sp.factor(cmax))

# The only always-negative summand is j=1. The j=2,3,4 summands
# are negative only at gap 6. At fixed p all losses are bounded
# by taking b=p-7, m=2. Compare each worst-case loss to the base
# 1/(5*binom(p,5)), then prove this ratio decreasing for p>=9.
p = 9+x
for j,c in enumerate([cmax,c2,b+1,sp.Integer(1)],1):
    C = c.subs(b,p-7)
    n = p-j
    delta = sp.Poly(2*(2*n+3)*(p-4)*C-n*(p+1)*C.subs(x,x+1),x)
    scale, prim = delta.clear_denoms()[1].primitive()
    assert all(v>=0 for v in prim.all_coeffs()) and prim.eval(0)>0
    print("loss ratio decreases, j",j,"positive polynomial (ascending, primitive):",
          list(reversed(prim.all_coeffs())))
L = (9,8,6,4,2)
scaled_lower = 5*comb(9,5)*formula(L,(2,))
print("all cubic family: P'(0) >= ",scaled_lower,"/(5*binom(p,5)); p=a+1",
      "max total relative loss",1-scaled_lower)
assert 0 < scaled_lower < 1

# Exact audit of coverage from the previous runs.
print("linear two-notch boxes/notches",
      sum([73,42,27,20,16,12,10]+[6]*8),
      sum([244794,51835,20436,8380,4742,2816,1771]+[273]*8))
blocks = [(1784,185480),(505,64820),(203,33467),(90,17950),(29,5911),(13,2892),
          (325,63375),(924,104412),(27,9198),(27,9702),(27,9810),(27,11052),
          (27,11313),(18,6708),(22,7791)]
print("full polynomials and strictly positive nonconstant coefficients",
      tuple(map(sum,zip(*blocks))))
```
