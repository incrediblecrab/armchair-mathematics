```python
from math import comb as C
from fractions import Fraction as F
from functools import cache
from collections import Counter
import sympy as sp

def add(out, p, shift, scale):
    for i,c in enumerate(p):
        out[shift+i] += scale*c

@cache
def uniform(t,s):
    if t == 0:
        return (1,)
    out = [0]*t
    for i in range(t):
        d = t-i
        for j in range(d):
            # Signed partial sum of the Boolean Mobius coefficients below the top.
            add(out,uniform(i,i),j,(-1)**(d+j+1)*C(s,i)*C(s-i-1,j))
    return tuple(out)

def direct(r,q,h,a,b):
    n,k = q*q,r-1
    counts = [(k,C(n,k)-a*C(q,k)-b*C(h,k)),(q,a),(h,b)]
    assert min(c for s,c in counts) >= 0
    H = [0]*r
    for s,c in counts:
        add(H,uniform(k,s),0,c)  # coatom to top: reduced kernel is 1
    for i in range(k):
        d = r-i
        for j in range(d-1):
            add(H,uniform(i,i),j,(-1)**(d+j+1)*C(n,i)*C(n-i-1,j))
        # Last partial sum also visits the coatoms containing the i-set.
        last = sum(c*C(s,i)*C(s-i-1,d-2) for s,c in counts)-C(n,i)*C(n-i-1,d-2)
        add(H,uniform(i,i),d-1,last)
    assert H == H[::-1]
    if not (a or b):
        assert tuple(H) == uniform(r,n)
    g = []
    for j in range(k//2+1):
        g.append(H[j])
        for i in range(k-2*j+1):
            H[i+j] -= g[-1]*C(k-2*j,i)
    assert not any(H)
    return tuple(g)

def polar(p,q):
    return p[1]*q[1]-2*(p[0]*q[2]+p[2]*q[0])

def minimum(G,A,B,L):
    vertices = [(0,0),(L,0),(0,L)]
    pts = vertices[:]
    for (a,b),(c,d) in zip(vertices,vertices[1:]+vertices[:1]):
        p = G(a,b)
        w = tuple(y-x for x,y in zip(p,G(c,d)))
        if polar(w,w):
            t = F(-polar(p,w),polar(w,w))
            if 0<t<1:
                pts.append((a+t*(c-a),b+t*(d-b)))
    u,v,w = polar(A,A),polar(A,B),polar(B,B)
    x,y = -polar(G(0,0),A),-polar(G(0,0),B)
    det = u*w-v*v
    if det:
        a,b = F(x*w-y*v,det),F(u*y-v*x,det)
        if a>0 and b>0 and a+b<L:
            pts.append((a,b))
    # A nonisolated stationary line through the interior meets the boundary.
    return min((polar(G(a,b),G(a,b)),a,b) for a,b in pts)

z = sp.Symbol("z")
def sturm(g):
    p = sp.Poly.from_list(g[::-1],gens=z,domain=sp.QQ)
    s = p.sqf_part()
    seq = s.sturm()
    def V(v):
        v = [x>0 for x in v if x!=0]
        return sum(1 for x,y in zip(v,v[1:]) if x!=y)
    return (p.degree(),s.degree(),V([(-1)**t.degree()*t.LC() for t in seq]),
            V([t.eval(0) for t in seq]),V([t.LC() for t in seq]))

probes = sorted({F(i,j) for i in range(1,41) for j in range(1,81)}
                | {F(2)**i for i in range(-20,18)})
def separators(ps):
    ps = sorted(set(ps))
    d = len(ps[0])-1
    runs = [(1,None)]
    for t in probes:
        a,b = t.as_integer_ratio()
        vals = [sum(c*(-a)**i*b**(d-i) for i,c in enumerate(p)) for p in ps]
        sign = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        if sign and sign != runs[-1][0]:
            runs.append((sign,t))
        elif sign and runs[-1][1] is not None and sign==runs[-1][0]:
            old = runs[-1][1]
            if a+b < old.numerator+old.denominator:
                runs[-1] = (sign,t)
    if runs[-1][0] != (-1)**d:
        runs.append(((-1)**d,None))
    if len(runs)==d+1:
        return [str(-t) for _,t in runs[1:-1]]

for r in (6,9,11):
    polys,stats = {},Counter()
    for q in (17,67,257):
        L = q**(r-1)
        for h in (r,(q+r)//2):
            def P(a,b):
                return direct(r,q,h,a,b)
            U = P(0,0)
            A,B = [tuple(x-y for x,y in zip(p,U)) for p in (P(1,0),P(0,1))]
            def G(a,b):
                return tuple(u+a*x+b*y for u,x,y in zip(U,A,B))
            polys[q,h] = [G(0,0),G(L,0),G(0,L)]
            assert polys[q,h] == [U,P(L,0),P(0,L)]
            assert all(min(p)>0 for p in polys[q,h])
            if q==17 and h==r:
                print("benchmark r,U,A,B:",r,U,A,B)
            if r==6:
                D,a,b = minimum(G,A,B,L)
                print("minimum q,h,D,a,b:",q,h,str(D),str(a),str(b))
                if D<0:
                    for m in range(max(0,int(a)-2),min(L,int(a)+3)+1):
                        for n in range(max(0,int(b)-2),min(L-m,int(b)+3)+1):
                            v = P(m,n)
                            if polar(v,v)<0:
                                print("FAIL",r,q,h,m,n,v,polar(v,v),sturm(v))
                                raise SystemExit
            else:
                for i in range(9):
                    for j in range(9-i):
                        a,b = i*L//8,j*L//8
                        v = G(a,b)
                        key = sturm(v)
                        stats[key] += 1
                        if key[2]-key[4] < key[1]:
                            v2 = P(a,b)
                            assert v2==v and sturm(v2)==key
                            print("FAIL",r,q,h,a,b,v2,key)
                            raise SystemExit
    if stats:
        print("r, (degree,squarefree degree,Vminus,Vzero,Vplus):",r,dict(stats))
    sep = separators([p for triple in polys.values() for p in triple])
    print("r, common separating points from zero toward -infinity:",r,sep)
    if sep is None:
        print("per triangle:",{k:separators(v) for k,v in polys.items()})
```
