```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, gcd
import numpy as np
import sympy as S

# Hold (prefix size, final block, row) = (36,19,15) fixed. Vary every
# ordered prefix of length <=4. Unlike an arbitrary pencil, the two-group
# subtotal below keeps exactly the weights supplied by that prefix.
@cache
def cycle(d,k):
    b = comb(d-k-1,k-1) if k else 0
    return comb(d-k,k)+b, b

def moves(l,r,only_x=None):
    x,y,z = l
    for a in range(min(r,(r+x)//2)+1):
        X = x+r-2*a
        if only_x is not None and X != only_x:
            continue
        A,U = cycle(r+x,a)
        for b in range(max(0,r-a-(r+z)//2), min(r-a,(r+y)//2)+1):
            c = r-a-b
            B,V = cycle(r+y,b)
            C,W = cycle(r+z,c)
            w, rem = divmod(x*U*B*C+y*A*V*C+z*A*B*W,r)
            assert rem == 0
            if w:
                yield (X,y+r-2*b,z+r-2*c),w

@cache
def final(l):
    # The first seven ordinary coefficients determine gamma by linearity;
    # palindromicity applies after summing the y,z-swapped incoming terms.
    row = [0]*7
    for (_,y,z),k in moves(l,19,30):
        assert y//2+z//2 == 12
        if y//2 <= 6:
            row[y//2] += k
    g = []
    for j in range(7):
        g.append(row[j]-sum(c*comb(12-2*h,j-h) for h,c in enumerate(g)))
    return tuple(g)

@cache
def tail(l):
    r = 37-sum(l)
    assert r >= 1
    vec = [0]*21
    for e,k in moves(l,r):
        g = final(e)
        for j,c in enumerate(g):
            v = k*c
            vec[j] += v
            if e[0] == 11:
                vec[7+j] += v
            elif e[0] == 31:
                vec[14+j] += v
    return tuple(vec)

@cache
def early(l,r):
    return tuple(moves(l,r))

def insert(f,r):
    out = Counter()
    for l,w in f.items():
        for e,c in early(l,r):
            out[e] += w*c
    return out

def prim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [c//d for c in p]

def sturm(p):
    # Positive rescaling during pseudo-division preserves Sturm signs.
    A = prim(p)
    B = prim([j*c for j,c in enumerate(A) if j])
    chain = [A]
    while B:
        chain.append(B)
        R = A
        while len(R) >= len(B):
            a,b = R[-1],B[-1]
            off = len(R)-len(B)
            R = [abs(b)*c for c in R]
            for j,c in enumerate(B):
                R[off+j] -= (a if b>0 else -a)*c
            R = prim(R)
        A,B = B,[-c for c in R]
    if len(chain[-1]) > 1:
        t = S.Symbol("t")
        q = S.Poly.from_list(list(reversed(p)),t,domain=S.ZZ).sqf_part()
        return sturm([int(c) for c in q.all_coeffs()[::-1]])
    def V(s):
        s = [a>0 for a in s if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(chain[0])-1, (V([f[-1]*(-1)**(len(f)-1) for f in chain]),
                             V([f[0] for f in chain]),V([f[-1] for f in chain]))

def ordinary(g):
    return tuple(sum(c*comb(12-2*j,k-j) for j,c in enumerate(g) if j<=k<=12-j)
                 for k in range(13))

def evaluate_minus(g,q):
    a,b = -q.numerator,q.denominator
    v,den = g[-1],1
    for c in reversed(g[:-1]):
        den *= b
        v = a*v+c*den
    return v

counts = Counter()
bounds = {}
actual = []
first = None
def inspect(pre,f):
    global first
    p = pre+(36-sum(pre),19)
    vec = [0]*21
    for l,w in f.items():
        for j,k in enumerate(tail(l)):
            vec[j] += w*k
    G,g,h = vec[:7],vec[7:14],vec[14:]
    assert G[0]>0 and g[0]>0 and h[0]>0
    deg,vs = sturm(G)
    if (deg,vs) != (6,(6,0,0)):
        P = ordinary(G)
        sqf,sv = sturm(P)
        print("Exceptional actual row:",p,15,"P ascending",P,"sqf degree, Sturm",sqf,sv,flush=True)
        if sv[0]-sv[2] < sqf:
            raise SystemExit
    counts["summed gamma",deg,vs] += 1
    H = tuple(a+b for a,b in zip(g,h))
    dh,vh = sturm(H)
    counts["true two-group subtotal",dh,vh] += 1
    if dh>vh[0]-vh[2] and (first is None or (len(p),p)<(len(first[0]),first[0])):
        first = p,g,h,dh,vh,ordinary(G)
    for name,val in [("G31(0)/G11(0)",Fraction(h[0],g[0])),
                     ("pair share of full constant",Fraction(h[0]+g[0],G[0]))]:
        if name not in bounds:
            bounds[name] = [(val,p),(val,p)]
        if val < bounds[name][0][0]:
            bounds[name][0] = val,p
        if val > bounds[name][1][0]:
            bounds[name][1] = val,p
    actual.append((p,G))

def visit(pre,f):
    inspect(pre,f)
    if len(pre)<3:
        for r in range(1,36-sum(pre)):
            visit(pre+(r,),insert(f,r))

visit((),{(1,0,0):1})
assert len(actual) == sum(comb(35,j) for j in range(4)) == 7176
print("Fixed r=19, i=15, all prefixes of size 36 with <=4 parts:",dict(counts))
print("Exact extrema and attaining profiles:",bounds)
if first:
    p,g,h,dh,vh,P = first
    print("Nonreal subtotal at TRUE relative weights (NOT full row):",p,15,
          "ascending G11,G31:",g,h,"subtotal square-free degree, variations",dh,vh,
          "actual P ascending:",P,"actual square-free degree, variations:",sturm(P))

# Try a single rational separator list for all full rows. Numerical roots
# merely propose it; report success only after every exact sign check.
rs = []
for p,G in actual:
    rr = np.roots([c/max(G) for c in reversed(G)])
    if any(v.real>=0 or abs(v.imag)>-1e-7*v.real for v in rr):
        break
    rs.append(sorted(-v.real for v in rr))
if len(rs)==len(actual):
    cuts = []
    for j in range(5):
        lo,hi = max(v[j] for v in rs),min(v[j+1] for v in rs)
        if lo>=hi:
            break
        for b in range(1,100001):
            q = Fraction(int(b*lo)+1,b)
            if lo<float(q)<hi:
                cuts.append(q)
                break
    if len(cuts)==5 and all(G[0]>0 and G[-1]>0 and all(
            (-1)**j*evaluate_minus(G,q)>0 for j,q in enumerate(cuts,1)) for _,G in actual):
        print("Certified COMMON full-row cuts in increasing w=-gamma-variable:",cuts,
              "with endpoints 0 and +infinity; 7176*12 =",7176*12,"simple negative ordinary zeros.")
    else:
        print("No joint sign certificate obtained; individual exact Sturm counts are reported above.")
```
