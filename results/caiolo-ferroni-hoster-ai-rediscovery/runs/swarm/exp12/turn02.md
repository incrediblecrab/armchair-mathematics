```python
from functools import cache
from math import comb, factorial
from sympy import ZZ
from sympy.polys.rings import ring

R, u, k = ring("u,k", ZZ)
q = 2 + u
one, zero = R.one, R.zero

@cache
def ga(n, j):
    if j == 0 or j == n:
        return one
    return ga(n-1, j-1) + q**j * ga(n-1, j)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at(p, U, K):
    return sum(int(z)*U**i*K**j for (i,j),z in p.items())

fall = [one]
for j in range(6):
    fall.append(fall[-1]*(k-j))

def add_step(dest, lower, weight, length):
    for i, v in enumerate(lower):
        w = v*weight
        for j in range(length):
            dest[i+j] += w

for fam,D,A in [('two pages',5,True), ('attached planes',2,False)]:
    # Independent calculation from Propositions 4.6 and 4.7, with q=2+u
    # already substituted. No interpolation or degree bound is needed.
    F = {}
    H = [zero]*7
    for r in range(7):
        for s in range(min(r,D)+1):
            for a in range(min(r-s, 2 if A else 7)+1):
                b = r-s-a
                f = [zero]*(r+1) if r else [one]
                for (h,i,j), v in F.items():
                    d = r-h-i-j
                    if d <= 0 or h>s or i>a or j>b:
                        continue
                    below = ga(s,h)*(comb(a,i) if A else ga(a,i))*comb(b,j)
                    below *= q**((s-h)*(i+(0 if A else j)))
                    add_step(f, v, (-1)**(d+1)*below, d+1)
                F[s,a,b] = f
                pop720 = (720//factorial(b))*fall[b]*ga(D,s)
                pop720 *= (comb(2,a) if A else ga(7,a))
                pop720 *= q**((D-s)*(a+(0 if A else b)))
                d = 7-r
                # F_top contributes [d+1]_x; H_top cancels its last term.
                add_step(H, f, (-1)**(d+1)*pop720, d)
    assert H == H[::-1]
    G = []
    for i in range(4):
        G.append(H[i]-sum((v*comb(6-2*j,i-j) for j,v in enumerate(G)),zero))
    assert G[0].evaluate(k,0) == (720*q**20 if A else 720*q**21*ga(8,6)).evaluate(k,0)
    P = disc(G)
    print(fam, "gamma (nonzero terms, minimum coefficient, constant) for 720*G:")
    print([(len(p),min(map(int,p.values())),at(p,0,0)) for p in G])
    print("720^4*discriminant: term count, minimum coefficient, constant:",
          len(P), min(map(int,P.values())), at(P,0,0))
    assert min(P.values()) > 0 and at(P,0,0)>0
    assert min(G[3].values())>0 and at(G[3],0,0)>0
    print("q=2, parameter=8, H* ascending:",[at(p,0,8)//720 for p in H])
    print("q=2, parameter=8, gamma discriminant:",at(P,0,8)//720**4,flush=True)
```
