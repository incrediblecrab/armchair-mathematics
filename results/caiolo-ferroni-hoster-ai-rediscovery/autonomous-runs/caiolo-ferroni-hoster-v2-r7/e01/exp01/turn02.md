```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import defaultdict
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, q, t = ring("q,t", sp.ZZ)
O, I = R.zero, R.one

@cache
def gb(n,k,v):
    if not 0 <= k <= n:
        return O
    if k == 0 or k == n:
        return I
    return gb(n-1,k-1,v) + v**k*gb(n-1,k,v)

def gamma_basis(r, deleted):
    # G_s(a,b) = sum C[i,j,s] [a:i]_q [b:j]_t for every a+b+1 >= r.
    # Proper flats have rank < r; the original top supplies their multiplicities.
    h = (r-1)//2
    F, C = {}, {}
    types = sorted((v for v in product(range(2), range(r), range(r))
                    if sum(v)<r and not (deleted and v==(1,0,0))), key=sum)
    for e,i,j in types:
        f = [O]*(h+1)
        if e+i+j==0:
            f[0] = I
        for (l,k,m), g in F.items():
            if l>e or k>i or m>j:
                continue
            d = e+i+j-l-k-m
            z = (-1)**(d+1)*gb(i,k,q)*gb(j,m,t)*q**((e-l)*k)*t**((e-l)*m)
            for s in range(h+1):
                f[s] += z*sum(g[max(0,s-d):s+1], O)
        F[e,i,j] = f
        d = r-e-i-j
        z = (-1)**(d+1)*q**((1-e)*i)*t**((1-e)*j)
        # Last factor of A^{-1}B: subtract [d+1]_x and add x^d.
        c = C.setdefault((i,j),[O]*(h+1))
        for s in range(h+1):
            c[s] += z*sum(f[max(0,s-d+1):s+1], O)
    for c in C.values():
        for s in range(h+1):
            for k in range(s+1,h+1):
                c[k] -= comb(r-1-2*s,k-s)*c[s]
    return C

def specialize(C,a,b):
    return [sum((c[k]*gb(a,i,q)*gb(b,j,t) for (i,j),c in C.items()), O)
            for k in range(len(next(iter(C.values()))))]

for deleted in (False,True):
    G = specialize(gamma_basis(7,deleted),5,1)
    diag = []
    for g in G:
        co = defaultdict(int)
        for (i,j),v in g.items():
            co[i+2*j] += int(v)
        diag.append({k:v for k,v in co.items() if v})
    print("line t=q^2, deleted",deleted,"leading (q-degree,coefficient) of gamma_0,...,gamma_3:",
          [(max(c),c[max(c)]) for c in diag], flush=True)
    # Exact Newton diagram at the proposed multiple root, y=1+x.
    rows = []
    for s in range(7):
        row = defaultdict(int)
        for k,g in enumerate(diag):
            j = s-(6-2*k)
            if 0<=j<=k:
                for n,v in g.items():
                    row[n] += v*comb(k,j)*(-1)**(k-j)
        row = {n:v for n,v in row.items() if v}
        rows.append((max(row),row[max(row)]) if row else None)
    print("leading (q-degree,coefficient) of [y^s]H*(-1+y), s=0,...,6:",rows,flush=True)

@cache
def shift(A,i,v):
    # Split an i-space in A+n by intersection with the fixed A-space.
    return [(k,gb(A,i-k,v)*v**(k*(A-i+k))) for k in range(max(0,i-A),i+1)]

@cache
def pair(i,j,v):
    # [n:i][n:j] expanded in [n:s], by the span of the ordered pair.
    return [(s,gb(s,i,v)*gb(i,i+j-s,v)*v**((s-i)*(s-j)))
            for s in range(max(i,j),i+j+1)]

def shifted_discriminant(C,A,B):
    # Here a=A+n, b=B+m, with both n,m arbitrary nonnegative integers.
    P = {}
    for (i,j),c in C.items():
        for k,x in shift(A,i,q):
            for l,y in shift(B,j,t):
                w = x*y
                p = P.setdefault((k,l),[O,O,O])
                for s in range(3):
                    p[s] += w*c[s]
    D = defaultdict(lambda: O)
    for u,v in combinations_with_replacement(P,2):
        f,g = P[u],P[v]
        w = (f[1]*g[1]-2*(f[0]*g[2]+f[2]*g[0]))*(1 if u==v else 2)
        if w:
            for k,x in pair(u[0],v[0],q):
                for l,y in pair(u[1],v[1],t):
                    D[k,l] += w*x*y
    return D

def shifted_coeffs(p):
    z,w = defaultdict(int),defaultdict(int)
    for (i,j),c in p.items():
        for k in range(i+1):
            z[k,j] += int(c)*comb(i,k)*2**(i-k)
    for (k,j),c in z.items():
        for l in range(j+1):
            w[k,l] += c*comb(j,l)*2**(j-l)
    return w

for deleted in (False,True):
    C = gamma_basis(6,deleted)
    for A,B in [(4,1),(3,2)]:
        D = shifted_discriminant(C,A,B)
        npos = nneg = 0
        bad = []
        for u,p in sorted(D.items()):
            w = shifted_coeffs(p)
            npos += sum(v>0 for v in w.values())
            nneg += sum(v<0 for v in w.values())
            if any(v<0 for v in w.values()):
                bad.append(u)
            if u==(0,0):
                base = w[0,0]
        print("all rank-six truncations from anchor", (A,B), "deleted",deleted,
              "base constant",base,"nonzero Gaussian basis terms",sum(bool(p) for p in D.values()),
              "total positive/negative shifted monomials",npos,nneg,
              "basis terms with any negative",bad,flush=True)
```
