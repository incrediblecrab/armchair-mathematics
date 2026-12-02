```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

shape = (3,) * 9
N = 3**9
bits = list(product((0, 1), repeat=3))
zero = (0, 0, 0)
Y = sp.Symbol("y")

def geometry(r, collide, line):
    # collide=1 means g(9)=1 at rank 9, or g(9)=g(8) at rank 10.
    g = ([1,2,3,4,5,6,1,1,1 if collide else 2] if r == 9
         else [1,2,3,4,5,6,7,8,8 if collide else 9])
    lines = {"123","456","157","247","168","348","269","359"}
    if line:
        lines.add("789")
    a = np.full(shape, 60, dtype=np.int16)
    for b in product((0,1), repeat=9):
        J = [i for i in range(9) if b[i]]
        p = min(3, len(J)) - int("".join(str(i+1) for i in J) in lines)
        a[tuple(2*t for t in b)] = p + len({g[i] for i in J})
    # Separable min over J of p(J) + sum outside J of capped counts.
    for i in range(9):
        v = np.moveaxis(a, i, 0)
        lo, hi = v[0].copy(), v[2].copy()
        for t in range(3):
            v[t] = np.minimum(lo+t, hi)
    raw = int(a.flat[-1])
    local = int(a[(0,)*6+(1,1,2)])
    a = np.minimum(a,r)
    flat = np.ones(shape,dtype=bool)
    for i in range(9):
        v, f = np.moveaxis(a,i,0), np.moveaxis(flat,i,0)
        f[:-1] &= v[:-1] < v[1:]
    ix = [np.flatnonzero((a==k) & flat) for k in range(r+1)]
    assert ix[0].tolist()==[0] and ix[r].tolist()==[N-1]
    return ix, raw, local

def zeta(A, ns):
    # Sum over actual subsets of a representative of each target flat type.
    v = A.reshape(shape+(A.shape[-1],))
    for i,n in enumerate(ns):
        t = np.moveaxis(v,i,0)
        t[2] += t[0] + n*t[1]
        t[1] += t[0]
    return A

def kernel(d, last):
    m = d-int(last)
    return [(-1)**(d+1+j)*comb(m-j,j) for j in range(m//2+1)]

def gamma(ix, ns):
    # Props. 4.6-4.7 in the gamma basis, not the ordinary Chow recursion.
    r = len(ix)-1
    Z = []
    for h in range(r+1):
        last = h==r
        V = np.zeros((len(ix[h]),1+(h-int(last))//2),dtype=np.int64)
        if h==0:
            V[0,0] = 1
        for k in range(h):
            B = Z[k][ix[h]]
            for j,c in enumerate(kernel(h-k,last)):
                V[:,j:j+B.shape[1]] += c*B
        if last:
            return tuple(map(int,V[0]))
        A = np.zeros((N,V.shape[1]),dtype=np.int64)
        A[ix[h]] = V
        Z.append(zeta(A,ns))

def flag_gamma(ix,ns):
    # Independent Thm. 4.9 computation: all flag f's, then Boolean inversion.
    r = len(ix)-1
    f = [0]*(1<<(r-1))
    def visit(mask, h, down):
        f[mask] = int(down[-1,0])
        for k in range(h+1,r):
            A = np.zeros((N,1),dtype=np.int64)
            A[ix[k]] = down[ix[k]]
            visit(mask | (1<<(k-1)), k, zeta(A,ns))
    visit(0,0,np.ones((N,1),dtype=np.int64))
    for i in range(r-1):
        for m in range(len(f)):
            if (m>>i)&1:
                f[m] -= f[m^(1<<i)]
    ans = [0]*(1+(r-1)//2)
    for s in range(1<<(r-2)):
        if not s & (s<<1):
            ans[s.bit_count()] += f[(len(f)-1)^s]
    return tuple(ans)

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def evaluate(C,n):
    out = [0]*5
    for b,v in C.items():
        w = 1
        for j in range(3):
            if b[j]:
                w *= n[j]-2
        for i in range(5):
            out[i] += w*v[i]
    return tuple(out)

def sturm(v):
    P = sp.Poly.from_list(v[::-1], gens=Y, domain=sp.QQ)
    S = P.sturm()
    def variations(xs):
        a = [sp.sign(x) for x in xs if x!=0]
        return sum(a[i]!=a[i-1] for i in range(1,len(a)))
    return (P.degree(), P.sqf_part().degree(),
            variations([(-1)**q.degree()*q.LC() for q in S]),
            variations([q.eval(0) for q in S]), variations([q.LC() for q in S]))

coeffs, actual = {}, {}
for r in (9,10):
    checks = Counter()
    grid = (2,3,4) if r==9 else (2,3,5)
    for collide,line in product((0,1),repeat=2):
        ix,raw,local = geometry(r,collide,line)
        C = {b: gamma(ix,(2,)*6+tuple(2+t for t in b)) for b in bits}
        assert flag_gamma(ix,(2,)*9)==C[zero]
        print("seed r,collision,line,raw,local,proper_types,G:",
              r,collide,line,raw,local,sum(map(len,ix[:-1])),C[zero],flush=True)
        # Each coordinate enters any chain multiplicity at most linearly:
        # only a singleton choice followed by the full block contributes n_i.
        for j in range(3):
            for b in bits:
                if b[j]:
                    lo = b[:j]+(0,)+b[j+1:]
                    C[b] = sub(C[b],C[lo])
        coeffs[r,collide,line] = C
        for n in product(grid,repeat=3):
            v = evaluate(C,n)
            actual[r,collide,line,n] = v
            cert = sturm(v)
            checks[cert] += 1
            if cert!=(4,4,4,0,0):
                print("inspect",r,collide,line,n,v,cert,flush=True)
        n = (grid[-1],grid[1],grid[-1])
        assert evaluate(C,n)==gamma(ix,(2,)*6+n)
    print("Sturm (degree,squarefree degree,V(-inf),V(0),V(+inf)):",r,checks)
    mixed = [sub(sub(actual[r,1,1,n],actual[r,1,0,n]),
                 sub(actual[r,0,1,n],actual[r,0,0,n]))
             for n in product(grid,repeat=3)]
    print("mixed (line effect with collision minus without), seed, nonzero count, constant range:",
          r,mixed[0],sum(any(v) for v in mixed),(min(v[0] for v in mixed),max(v[0] for v in mixed)))

def scaled(v,t):
    # denominator^4 G(-t), t positive rational
    a,b=t.numerator,t.denominator
    return sum(c*(-a)**i*b**(4-i) for i,c in enumerate(v))

probes = sorted({Fraction(a,2**k) for a in range(1,17) for k in range(15)})
for ranks in [(9,), (10,), (9,10)]:
    group = [C for (r,_,_),C in coeffs.items() if r in ranks]
    print("unbounded final-three sizes; ranks",ranks)
    print("smallest constant,leading over all shifted monomials:",
          [min(v[j] for C in group for v in C.values()) for j in (0,4)])
    print("smallest seed constant,leading:",
          [min(C[zero][j] for C in group) for j in (0,4)])
    prev = Fraction(0)
    for sign in (-1,1,-1):
        for t in probes:
            if t<=prev:
                continue
            least = min(sign*scaled(v,t) for C in group for v in C.values())
            seed = min(sign*scaled(C[zero],t) for C in group)
            if least>=0 and seed>0:
                print("probe,sign,min signed monomial,min signed seed:",-t,sign,least,seed)
                prev=t
                break
        else:
            print("no further common probe found")
            break
```
