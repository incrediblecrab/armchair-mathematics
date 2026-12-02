```python
from functools import cache
from itertools import product
from fractions import Fraction
from sympy import Matrix, ZZ
from sympy.polys.rings import ring

@cache
def gaussian(n, k, q):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def flags(U, r, q, s, delete):
    D, I, J = U
    f = [1] + [0] * ((1 << (r-1)) - 1)
    for e in range(min(D, r-1) + 1):
        for i in range(min(I, r-1-e) + 1):
            for j in range(min(J, r-1-e-i) + 1):
                V = (e, i, j)
                k = e+i+j
                if k == 0 or (delete and V == (1,0,0)):
                    continue
                n = (gaussian(D,e,q) * gaussian(I,i,q) * gaussian(J,j,s)
                     * q**((D-e)*i) * s**((D-e)*j))
                bit = 1 << (k-1)
                for m, v in enumerate(flags(V, k, q, s, delete)):
                    f[bit+m] += n*v
    return tuple(f)

def gamma(U, r, q, s, delete=False):
    h = list(flags(U,r,q,s,delete))
    for k in range(r-1):
        bit = 1 << k
        for m in range(len(h)):
            if m & bit:
                h[m] -= h[m ^ bit]
    g = [0] * ((r-1)//2+1)
    full = len(h)-1
    for m in range(1 << (r-2)):
        if not (m & (m >> 1)):
            g[m.bit_count()] += h[full ^ m]
    return tuple(g)

def disc(g):
    if len(g) == 4 and g[3] != 0:
        a,b,c,d = g
        return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    a,b,c = g[:3]
    return b*b-4*a*c if c != 0 else 1

assert gamma((1,2,2),5,2,2) == (64,560,225)
print("control", gamma((1,2,2),5,2,2), disc((64,560,225)), flush=True)

R,u,v = ring("u,v", ZZ)

def shifted_certificate(U, delete):
    _,I,J = U
    # In a descending flag the Gaussian factors in I have total degree
    # at most binom(I,2); the common dimension drops only once, costing
    # at most I additional powers of q. The s bound is analogous.
    assert U[0] == 1
    B,C = I*(I+1)//2, J*(J+1)//2
    P = Matrix([[i**k for k in range(B+1)] for i in range(B+1)]).inv()
    Q = Matrix([[j**k for k in range(C+1)] for j in range(C+1)]).inv().T
    grid = [[gamma(U,7,i+2,j+2,delete) for j in range(C+1)] for i in range(B+1)]
    polys = []
    for h in range(4):
        coeff = P * Matrix([[g[h] for g in row] for row in grid]) * Q
        assert all(z.q == 1 for z in coeff)
        polys.append(R.from_dict({(i,j):int(coeff[i,j]) for i in range(B+1)
                                  for j in range(C+1) if coeff[i,j]}))
    def ev(p,x,y):
        return sum(int(z)*x**i*y**j for (i,j),z in p.items())
    assert tuple(ev(p,35,9) for p in polys) == gamma(U,7,37,11,delete)
    d = disc(polys)
    def stats(p):
        return (len(p), sum(z < 0 for z in p.values()), int(p.get((0,0),0)),
                int(min(p.values())))
    print("rank7", U, "delete",delete, "gamma(2,2)",grid[0][0],
          "gamma(2,32)",gamma(U,7,2,32,delete),flush=True)
    print("Delta(q=2+u,s=2+v): terms,negative,constant,min_nonzero",stats(d),
          "bidegree",(max(i for i,j in d),max(j for i,j in d)),flush=True)
    if any(z < 0 for z in d.values()):
        from math import comb
        for side in (0,1):
            ordered = {}
            for (i,j),z in d.items():
                if side:
                    i,j = j,i
                for k in range(j+1):
                    key = (i+j-k,k)
                    ordered[key] = ordered.get(key,0) + z*comb(j,k)
            print("ordered",side,stats({k:z for k,z in ordered.items() if z}),flush=True)
    orders = (2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,81,125,256,1024,65536)
    bad = [(q,s) for q in orders for s in orders if ev(d,q-2,s-2)<0]
    print("negative grid pairs",bad[:8],flush=True)
    if bad:
        q,s = bad[0]
        g = gamma(U,7,q,s,delete)
        print("candidate",U,delete,q,s,g,disc(g),flush=True)

shifted_certificate((1,3,3),True)
shifted_certificate((1,3,4),False)

orders = (2,3,4,5,7,8,16,64,1024)
for r in (5,6):
    count = 0
    worst = None
    for q in orders:
        dims = ([(d,a,b) for d in range(1,11) for a in range(1,11)
                  for b in range(a,11) if d+a+b >= 5] if r == 5 else
                [(2,a,b) for a in range(2,17) for b in range(a,17)])
        for U in dims:
            g = gamma(U,r,q,q)
            D = disc(g)
            count += 1
            if D < 0:
                print("candidate",U,r,q,g,D,flush=True)
                break
            score = Fraction(D,g[1]**2)
            if worst is None or score < worst[0]:
                worst = (score,U,q,g,D)
        else:
            flags.cache_clear()
            continue
        break
    if worst:
        score,U,q,g,D = worst
        print("retained rank",r,"checked",count,"minimum Delta/g1^2 at",
              U,q,"exact comparison","positive" if score>0 else "nonpositive",
              "gamma",g,"Delta",D,flush=True)
```
