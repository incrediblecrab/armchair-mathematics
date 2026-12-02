```python
from functools import cache
from itertools import combinations_with_replacement, permutations
from collections import Counter
from fractions import Fraction
from math import comb, prod, floor, ceil
import numpy as np
import sympy as sp

def grid(r, s):
    R = r*s
    d = (R-1)//2

    def covered(i, j):
        return R-(r-i)*(s-j)

    @cache
    def splits(v):
        c = Counter()
        for mask in range(1 << len(v)):
            kept = tuple(x for i,x in enumerate(v) if mask >> i & 1)
            rest = tuple(x for i,x in enumerate(v) if not (mask >> i & 1))
            c[kept,rest] += 1
        return tuple(c.items())

    @cache
    def lower_options(a, b):
        # a,b index coefficients in the ORIGINAL binomial basis binom(n_i,a_i).
        # A lower flat has complete supports A,B. Every partial clone is a
        # coloop of its restriction: it can be matched outside all complete
        # supports simultaneously. Its count on each omitted support must
        # equal that support's binomial index, since the lower interval no
        # longer depends on the multiplicity of the omitted support.
        out = []
        for (A,u),m in splits(a):
            for (B,v),n in splits(b):
                p,q = r-len(A),s-len(B)
                U = [sum(u[len(u)-i:]) for i in range(len(u)+1)]
                V = [sum(v[len(v)-j:]) for j in range(len(v)+1)]
                if any(U[i]+V[j] >= i*q+j*p-i*j
                       for i in range(len(U)) for j in range(len(V)) if i+j):
                    continue
                out.append((A,B,sum(u)+sum(v),m*n))
        return out

    @cache
    def solve(a, b, k, chow=False):
        # F = D^{-1}. Compute its bottom row on the matroid with these
        # complete supports plus k coloops. For H*=FV combine the top
        # term with the inverse recurrence, using V_d-D_d instead of -D_d.
        rank = covered(len(a),len(b))+k
        if not rank:
            return (1,)
        sums = [[0]*(rank-gap+1) for gap in range(rank+1)]
        for A,B,partial,m in lower_options(a,b):
            base = covered(len(A),len(B))+partial
            for h in range(k+1):
                if A==a and B==b and h==k:
                    continue
                gap = rank-base-h
                assert gap>0
                w = m*comb(k,h)
                dest = sums[gap]
                for i,z in enumerate(solve(A,B,partial+h)):
                    dest[i] += w*z
        out = [0]*(rank+1-int(chow))
        for gap in range(1,rank+1):
            sign = (-1)**(gap+1)
            for i,z in enumerate(sums[gap]):
                if z:
                    for j in range(gap+1-int(chow)):
                        out[i+j] += sign*z
        return tuple(out)

    def gamma(h):
        assert len(h)==R and h==h[::-1]
        h = list(h)
        g = []
        for i in range(d+1):
            g.append(h[i])
            for j in range(R-2*i):
                h[i+j] -= g[-1]*comb(R-1-2*i,j)
        assert not any(h)
        return tuple(g)

    rows = list(combinations_with_replacement(range(s),r))
    cols = list(combinations_with_replacement(range(r),s))
    original = np.array([[gamma(solve(a,b,0,True)) for b in cols] for a in rows],
                        dtype=object)

    def transform(points, keys, size, shifted):
        orbits = [set(permutations(k)) for k in keys]
        def term(v,k):
            if shifted:
                return prod(comb(size,j-i) if j>=i else 0 for i,j in zip(v,k))
            return prod(comb(n,j) for n,j in zip(v,k))
        return np.array([[sum(term(v,k) for k in orb) for orb in orbits] for v in points],
                        dtype=object)

    def evaluate(X,Y):
        return np.stack([X @ original[:,:,i] @ Y.T for i in range(d+1)],axis=-1)

    shifted = evaluate(transform(rows,rows,s,True),transform(cols,cols,r,True))
    gs = [tuple(g) for row in shifted for g in row if any(g)]
    def at(g,y):
        a,b = -y.numerator,y.denominator
        return sum(z*a**i*b**(d-i) for i,z in enumerate(g))

    separators = ([0,Fraction(1,16),Fraction(1,4),1] if R==9 else
                  [0,Fraction(1,128),Fraction(1,16),Fraction(1,4),1])
    mins = [min((-1)**i*at(g,Fraction(v)) for g in gs) for i,v in enumerate(separators)]
    mins.append(min(g[-1] for g in gs))
    assert min(mins)>0
    print("grid",r,s,"nonzero shifted orbits",len(gs),"independent exact minima",mins)

    # Locate uniform disjoint magnitude intervals, not just individual
    # roots. Floating point proposes endpoints; only integer signs decide.
    roots = []
    for g in gs:
        z = np.roots([float(v) for v in reversed(g)])
        assert len(z)==d and max(abs(x.imag) for x in z)<1e-8
        roots.append(sorted(-float(x.real) for x in z))
    for den in (1024,16384,262144,4194304):
        boxes = []
        for j in range(d):
            lo = max(0,floor(min(v[j] for v in roots)*den)-1)
            hi = ceil(max(v[j] for v in roots)*den)+1
            boxes.append((Fraction(lo,den),Fraction(hi,den)))
        gaps = [boxes[i+1][0]-boxes[i][1] for i in range(d-1)]
        if min(gaps)>0 and all(
            min((-1)**(j+e)*at(g,box[e]) for g in gs)>0
            for j,box in enumerate(boxes) for e in (0,1)
        ):
            print("all-offset magnitude intervals",[(str(a),str(b)) for a,b in boxes],
                  "uniform adjacent gap lower bound",str(min(gaps)))
            break
    else:
        raise ArithmeticError("failed to certify disjoint magnitude intervals")

    nrow = tuple(s+i for i in (0,4,64))
    ncol = tuple(r+i for i in ((1,16,64) if s==3 else (0,1,16,64)))
    X = transform([nrow],rows,s,False)
    Y = transform([ncol],cols,r,False)
    g = tuple(evaluate(X,Y)[0,0])
    t = sp.Symbol("t")
    p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ).sqf_part()
    chain = p.sturm()
    def variations(xs):
        a = [sp.sign(x) for x in xs if x!=0]
        return sum(x!=y for x,y in zip(a,a[1:]))
    vv = tuple(variations(xs) for xs in (
        [f.LC()*(-1)**f.degree() for f in chain],
        [f.eval(0) for f in chain], [f.LC() for f in chain]))
    print("unequal multiplicities",nrow,ncol,"ascending gamma",g,
          "square-free degree, Sturm variations",p.degree(),vv,flush=True)

for shape in [(3,3),(3,4)]:
    grid(*shape)
```
