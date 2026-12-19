```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from time import monotonic
import sympy as sp

# Try a second conic descent on unresolved five-subsets of the two
# surviving patterns. Only ONE of the first two quartics needs to split.
# Search for a certified rank-zero projection on the branch containing
# the constant solution; don't forbid a seed unless all branches close.
patterns=[
 (0,1,11,13,20,29,30,37,45,48,51,52,56),
 (0,2,5,11,19,23,26,36,45,48,54,55,56)]
t=sp.symbols("t")
def canon(J):
    a=J[0]; g=gcd(*(z-a for z in J))
    U=tuple((z-a)//g for z in J)
    return min(U,tuple(U[-1]-z for z in U[::-1]))
def sq(x): return x>=0 and isqrt(x)**2==x
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sc(n):
    assert n
    return (1 if n>0 else -1)*prod(p for p,e in fac(n) if e%2)
def ds(n):
    D=[1]
    for p,_ in fac(n): D += [p*d for d in D]
    return [s*d for d in D for s in (-1,1)]
def poly(f): return sp.Poly.from_list(list(f),t,domain=sp.ZZ)
def co(f): return tuple(map(int,f.all_coeffs()))
@lru_cache(None)
def original(v,w,z):
    return co(sp.Poly((v*t*t-w)**2+4*z*t*(t-1)*(w-v*t),t))
@lru_cache(None)
def factor(f):
    c,L=sp.factor_list(poly(f))
    assert all(e==1 for h,e in L)
    return int(c),tuple(co(h) for h,e in L)
def subs(f,U,V):
    out=poly((f[0],)); W=poly((1,))
    for c in f[1:]:
        W=W*V
        out=out*U+c*W
    return out

@lru_cache(None)
def quart(p,M):
    return ({x*x%M for x in range(M)},
            [(x*x%M,pow(x,4,M)) for x in range(M)],
            [(x*x%M,pow(x,4,M)) for x in range(0,M,p)])
@lru_cache(None)
def qok(p,M,d,A,c):
    R,U,V=quart(p,M)
    return (any((d*y+A*x+c)%M in R for x,y in U) or
            any((c*y+A*x+d)%M in R for x,y in V))
@lru_cache(None)
def alpha(A,B):
    tests=[]
    for p,_ in fac(2*B*(A*A-4*B)):
        M=p
        while M<=512:
            tests.append((M,p)); M*=p
    tests.sort(); S=[]
    for d in ds(B):
        c=B//d
        if d<0 and c<0 and (A<=0 or A*A<4*B): continue
        if sq(d) or sq(c) or all(qok(p,M,d%M,A%M,c%M) for M,p in tests):
            S.append(d)
    return tuple(sorted(S))
@lru_cache(None)
def cert(f):
    # For y²=d*f the quartic covariants map to
    # E:Y²=X³-27*d²*I*X-27*d³*J with X=3*d*(3*f'²-4*f*f'')/(4*f).
    # At t=infinity the indicated twist has a rational point. Reject
    # infinite-order images first using good reduction and Nagell-Lutz.
    a,b,c,h,e=f
    d=sc(a)
    I=12*a*e-3*b*h+c*c
    J=72*a*c*e+9*b*c*h-27*a*h*h-27*b*b*e-2*c**3
    A,B=-27*d*d*I,-27*d**3*J
    x=F(3*d*(3*b*b-8*a*c),4*a)
    y2=x*(x*x+A)+B
    assert sq(y2.numerator) and sq(y2.denominator)
    if x.denominator!=1: return None
    if y2:
        # If [2]P has nonintegral abscissa on this integral short
        # model, P has infinite order, so this projection cannot work.
        z=(3*x*x+A)**2/(4*y2)-2*x
        if z.denominator!=1: return None
        for _ in range(2):
            h2=z*(z*z+A)+B
            if not h2: break
            z=(3*z*z+A)**2/(4*h2)-2*z
            if z.denominator!=1: return None
    roots=sp.polys.polytools.ground_roots(poly((1,0,A,B)))
    for rr in roots:
        assert rr.q==1
        r=int(rr); a1=3*r; b1=3*r*r+A
        G=1
        for p,k in fac(b1):
            while k>=4 and a1%(G*G*p*p)==0: G*=p; k-=4
        aa,bb=a1//G**2,b1//G**4
        L=alpha(aa,bb)
        if len(L)>4: continue
        R=alpha(-2*aa,aa*aa-4*bb)
        if len(L)*len(R)==4: return d,aa,bb,r,G,L,R
    return None

def second(v,w,z,Z,f,g,d0):
    # d0*f has square leading coefficient. A line through the point at
    # infinity gives t=(d0*c-u²)/(2*sqrt(d0*a)*u-d0*b).
    a,b,c=f; h=isqrt(d0*a); assert h*h==d0*a
    num=poly((-1,0,d0*c)); den=poly((2*h,-d0*b))
    G=subs(g,num,den); H=subs(original(v,w,Z),num,den)
    cG,fg=factor(co(G)); cH,fh=factor(co(H))
    assert sum(len(f)-1 for f in fg)==4 and sum(len(f)-1 for f in fh)==8
    return cG,fg,cH,fh

inc=defaultdict(list)
for n,P in enumerate(patterns):
    for J in combinations(P,5): inc[canon(J)].append((n,J))
todo=sorted(inc,key=lambda I:(I[-1]>18,I[-1],I))
stats=Counter(); found=[]; first=None; start=monotonic()
for I in todo:
    if monotonic()-start>215: break
    stats["seeds attempted"]+=1
    finished=False
    for base in combinations(I,3):
        i,j,k=base; v,w=j-i,k-i
        for z,Z in (sorted(set(I)-set(base)),sorted(set(I)-set(base),reverse=True)):
            if not any(sq((z-x)*(z-y)) for x,y in combinations(base,2)): continue
            content,fg=factor(original(v,w,z-i))
            if len(fg)!=2 or not all(len(f)==3 for f in fg): continue
            for f,g in (fg,fg[::-1]):
                d0=sc(f[0])
                cG,G,cH,H=second(v,w,z-i,Z-i,f,g,d0)
                stats["second conics"]+=1
                if len(H)==1: continue
                stats["octic splits"]+=1
                key=(tuple(len(q)-1 for q in G),tuple(len(q)-1 for q in H))
                stats[key]+=1
                if first is None: first=(I,base,z,Z,f,d0,key)
                # A squareclass for any selected product is supported
                # on contents and pairwise resultants in its two families.
                # Here test its required value on the constant branch only.
                Q=G+H
                for n in range(1,min(4,len(Q))+1):
                    for ids in combinations(range(len(Q)),n):
                        if sum(len(Q[s])-1 for s in ids)!=4: continue
                        if set(ids)==set(range(len(G))): continue
                        p=co(prod((poly(Q[s]) for s in ids),start=poly((1,))))
                        rank=cert(p)
                        if rank is None: continue
                        out=(I,base,z,Z,content,f,g,d0,(cG,G,cH,H),ids,p,rank)
                        found.append(out); finished=True
                        print("RANK-ZERO CONSTANT BRANCH: seed, placement, base, extra indices, factor degrees, selected factors, model",
                              I,inc[I][0],base,(z,Z),key,ids,rank,flush=True)
                        if len(found)<=2: print("REBUILD",out,flush=True)
                        break
                    if finished: break
                if finished: break
            if finished: break
        if finished: break
    if len(found)>=8: break
print("exact second-descent census",sorted(stats.items(),key=lambda z:str(z[0])))
print("first split octic",first)
print("new constant-branch targets",[q[0] for q in found])
print("None is a complete slope list yet; no new SAT cuts or proposed counterexample.")
```
