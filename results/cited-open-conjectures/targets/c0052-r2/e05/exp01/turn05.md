```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb, gcd
import numpy as np
import sympy as S

# Look for a shorter, endpoint-free obstruction. Keep the two failing large
# final blocks fixed and change the shape and order of their prefixes.
z = S.Symbol("z")

@cache
def cycle(d,k):
    b = comb(d-k-1,k-1) if k else 0
    return comb(d-k,k)+b,b

def moves(l,r):
    x,y,z = l
    for a in range(min(r,(r+x)//2)+1):
        A,U = cycle(r+x,a)
        for b in range(max(0,r-a-(r+z)//2),min(r-a,(r+y)//2)+1):
            c = r-a-b
            B,V = cycle(r+y,b)
            C,W = cycle(r+z,c)
            w,rest = divmod(x*U*B*C+y*A*V*C+z*A*B*W,r)
            assert not rest
            if w:
                yield (x+r-2*a,y+r-2*b,z+r-2*c),w

def insert(f,r):
    g = Counter()
    for l,w in f.items():
        for out,k in moves(l,r):
            g[out] += k*w
    return g

def gamma(row):
    d=len(row)-1
    assert row == row[::-1]
    g=[]
    for j in range(d//2+1):
        g.append(row[j]-sum(c*comb(d-2*k,j-k) for k,c in enumerate(g)))
    return tuple(g)

def primitive(g):
    a=gcd(*g)
    return tuple(c//a for c in g)

def poly(g):
    return S.Poly.from_list(g[::-1],z,domain=S.ZZ)

def variations(P):
    q=poly(P).sqf_part()
    st=q.sturm()
    def V(values):
        sig=[S.sign(c) for c in values if c]
        return sum(a!=b for a,b in zip(sig,sig[1:]))
    return q.degree(), (V([s.LC()*(-1)**s.degree() for s in st]),
                         V([s.eval(0) for s in st]),V([s.LC() for s in st]))

@cache
def estimates(g):
    m=max(map(abs,g))
    rr=np.roots([c/m for c in g[::-1]])
    if any(v.real>=0 or abs(v.imag)>-1e-8*v.real for v in rr):
        return ()
    return tuple(sorted(-v.real for v in rr))

def cuts(lo,hi):
    for den in range(1,8193):
        q=Fraction(int(lo*den)+1,den)
        if lo<float(q)<hi:
            return S.Rational(q.numerator,q.denominator)
    return S.Rational(str((lo+hi)/2))

def exact_cut(g,h,q):
    f1,f2=poly(g),poly(h)
    assert f1.eval(-q)!=0 and f2.eval(-q)!=0
    assert f1.count_roots(-S.oo,0)==f1.degree() and f2.count_roots(-S.oo,0)==f2.degree()
    return int(f1.count_roots(-q,0)),int(f2.count_roots(-q,0))

base={(1,0,0):1}
one=insert(base,1)
two=insert(base,2)
singles=base
best={}
counts=Counter()
for p in range(1,43):
    singles=insert(singles,1)
    if p<6:
        continue
    fs = {
        (p,):insert(base,p),
        (1,p-1):insert(one,p-1),
        (p-1,1):insert(insert(base,p-1),1),
        (2,p-2):insert(two,p-2),
        (p-2,2):insert(insert(base,p-2),2),
        (1,)*p:singles
    }
    for r in (19,31):
        n=(p+r)//2
        # Only rows of nominal degree 4 through 16; discard on output only.
        trans={l:[(x//2,y//2,k) for (x,y,zz),k in moves(l,r) if 4<=n-x//2<=16]
               for l in set().union(*fs.values())}
        for pre,f in fs.items():
            rows=defaultdict(dict)
            for l,w in f.items():
                for i,j,k in trans[l]:
                    P=rows[i].setdefault(l[0],[0]*(n-i+1))
                    P[j]+=k*w
            for i,raw in rows.items():
                d=n-i
                candidates={}
                for x,P in raw.items():
                    g=gamma(P)
                    if g[0]>0 and g[-1]>0:
                        candidates[x]=primitive(g)
                if len(candidates)<2:
                    continue
                counts[r,"rows screened"]+=1
                roots={x:estimates(g) for x,g in candidates.items()}
                if not all(roots.values()):
                    counts[r,"not used for numerical proposals"]+=1
                    continue
                for rank in range(d//2-1):
                    x=max(roots,key=lambda x:roots[x][rank])
                    y=min(roots,key=lambda x:roots[x][rank+1])
                    lo,hi=roots[y][rank+1],roots[x][rank]
                    if hi<=lo*(1+1e-7):
                        continue
                    g,h=candidates[x],candidates[y]
                    q=cuts(lo,hi)
                    score=(d//2,sum(len(str(abs(c))) for c in g+h),p+r,len(pre),i)
                    keys=["all","two blocks"] if len(pre)==1 else ["all"]
                    if any(key not in best or score<best[key][0] for key in keys):
                        a,b=exact_cut(g,h,q)
                        if b-a<2:
                            continue
                        P=tuple(map(sum,zip(*raw.values())))
                        data=(score,pre+(r,),i,x,g,y,h,q,(a,b),P)
                        for key in keys:
                            if key not in best or score<best[key][0]:
                                best[key]=data
                    counts[r,"rows with proposed rank crossing"]+=1
                    break
print("Screen sizes (rank-crossing totals alone are not certificates):",dict(counts))
for key,(score,p,i,x,g,y,h,q,ab,P) in best.items():
    print(key,"profile, i:",p,i,"primitive groups (incoming x, ascending G):",x,g,y,h,
          "cut q and exact root counts on (-q,0):",q,ab,
          "summed P:",P,"actual square-free degree, variations:",variations(P))
    # Search integer convex weights after primitive normalization. Never
    # identify a reweighted sum as an actual conjecture row.
    found=False
    for level in range(0,8):
        for m in range(1,2**level*8+1):
            u=Fraction(m,2**level)
            # Normalize at the origin to make the scan insensitive to content.
            K=primitive(tuple(u.denominator*h[0]*a+u.numerator*g[0]*b for a,b in zip(g,h)))
            rr=np.roots([c/max(K) for c in K[::-1]])
            if max(abs(a.imag) for a in rr)<1e-7:
                continue
            deg,vs=variations(K)
            if vs[0]-vs[2]<deg:
                ratio=Fraction(u.numerator*g[0],u.denominator*h[0])
                print("Artificial combination g + lambda*h, lambda =",ratio,
                      "primitive coefficients",K,"square-free degree, variations",deg,vs)
                found=True
                break
        if found:
            break
```
