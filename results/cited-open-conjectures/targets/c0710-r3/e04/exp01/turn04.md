```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
from collections import Counter
import sympy as sp

P=(0,8,11,12,22,25,32,41,45,48,50,51,55)
def canon(I):
    a=I[0]; h=gcd(*(z-a for z in I))
    U=tuple((z-a)//h for z in I)
    return min(U,tuple(U[-1]-z for z in U[::-1]))
def sq(n): return n>=0 and isqrt(n)**2==n
def sqf(x): return sq(x.numerator) and sq(x.denominator)
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sc(n):
    assert n
    x=1 if n>0 else -1
    for p,e in fac(n):
        if e%2: x*=p
    return x
@lru_cache(None)
def ds(n):
    S=[1]
    for p,e in fac(n): S += [p*x for x in S]
    return tuple(d for x in S for d in (x,-x))
def bases(I):
    return [b for b in combinations(I,3)
            if all(any(sq((z-x)*(z-y)) for x,y in combinations(b,2))
                   for z in set(I)-set(b))]
short4={(0,1,4,9),(0,1,9,16)}
for u,v in [(1,x) for x in (2,3,4,5,6,8,9,13,15,16)]+[
    (2,3),(2,7),(2,11),(2,13),(2,15),(3,4),(3,5),(3,7),(3,8),(3,11),
    (4,5),(4,7),(4,9),(5,6),(5,8),(5,11),(5,12),(5,13),(6,11),
    (7,8),(7,9),(8,9)]:
    short4.add((0,u,v,u+v))
assert len(short4)==34
short={canon((0,*c)) for c in combinations(range(1,19),4)}
short={I for I in short if not any(canon(J) in short4 for J in combinations(I,4)) and bases(I)}
models={canon(J) for J in combinations(P,5) if bases(canon(J))}
print("unresolved double-split short classes / double-split model classes",len(short),len(models),flush=True)

T=sp.symbols('t')
def mul(f,g):
    a,b=f;c,d=g
    return a*c,a*d+b*c,b*d
@lru_cache(None)
def factors(v,w,z):
    poly=sp.Poly((v*T*T-w)**2+4*z*T*(T-1)*(w-v*T),T)
    c,fs=sp.factor_list(poly)
    assert all(e==1 for f,e in fs)
    raw=[tuple(map(int,f.all_coeffs())) for f,e in fs]
    if len(raw)==2:
        groups=[tuple(raw)]
    else:
        assert len(raw)==4 and all(len(f)==2 for f in raw)
        groups=[(mul(raw[0],raw[j]),mul(*[raw[k] for k in range(1,4) if k!=j])) for j in (1,2,3)]
    result=[]
    for f,g in groups:
        a,b,d=f; h,j,k=g
        res=(a*k-d*h)**2-(a*j-b*h)*(b*k-d*j)
        assert res
        result.append((int(c),f,g,res))
    return result
def charts(I):
    for base in bases(I):
        i,j,k=base
        z1,z2=sorted(set(I)-set(base))
        for U,V in product(factors(j-i,k-i,z1-i),factors(j-i,k-i,z2-i)):
            yield base,U,V

def disc(f):
    a,b,c=f
    return b*b-4*a*c
def mixed(f,g,d):
    a,b,c=f; h,j,k=g
    H=b*j-2*a*k-2*c*h
    A=-2*d*H;B=d*d*disc(f)*disc(g)
    assert B and A*A!=4*B
    G=1
    for p,e in fac(B):
        while e>=4 and A%(G*G*p*p)==0:
            e-=4;G*=p
    return A//G**2,B//G**4,G

@lru_cache(None)
def quart(p,M):
    return ({x*x%M for x in range(M)},
            [(x*x%M,pow(x,4,M)) for x in range(M)],
            [(x*x%M,pow(x,4,M)) for x in range(0,M,p)])
@lru_cache(None)
def quart_ok(p,M,d,A,c):
    R,U,V=quart(p,M)
    return (any((d*x4+A*x2+c)%M in R for x2,x4 in U) or
            any((c*x4+A*x2+d)%M in R for x2,x4 in V))
@lru_cache(None)
def alpha(A,B):
    mods=[]
    for p,e in fac(2*B*(A*A-4*B)):
        M=p
        while M<=1024:
            mods.append((M,p));M*=p
    mods.sort()
    S=[]
    for d in ds(B):
        c=B//d
        if sq(d) or sq(c):
            S.append(d);continue
        if d<0 and c<0 and (A<=0 or A*A<4*B): continue
        if all(quart_ok(p,M,d%M,A%M,c%M) for M,p in mods): S.append(d)
    return tuple(sorted(S))
@lru_cache(None)
def zero(A,B):
    L=alpha(A,B)
    if len(L)>4: return None
    R=alpha(-2*A,A*A-4*B)
    return (L,R) if len(L)*len(R)==4 else None

@lru_cache(None)
def torsion_overcover(A,B):
    # On a rank-zero model 9*x and 9*B/x are integral by Nagell-Lutz.
    X=set()
    for n in sp.divisors(abs(81*B)):
        for s in (-1,1):
            x=F(s*int(n),9)
            if sqf(x*(x*x+A*x+B)): X.add(x)
    return X
def solve_t(f,g,d,A,B,G):
    for x in torsion_overcover(A,B):
        z=x*G**2/(d*disc(g))
        a,b,c=(z.denominator*i-z.numerator*j for i,j in zip(f,g))
        if a==0:
            assert b or c
            if b: yield F(-c,b)
        elif sq(b*b-4*a*c):
            for e in (-1,1): yield F(-b+e*isqrt(b*b-4*a*c),2*a)
def normalized(I,base,t):
    i,j,k=base;v=j-i;w=k-i
    D=v*t*t-w
    if not D: return None
    h=4*t*(t-1)*(w-v*t)/D**2
    if h and all(1+(z-i)*h>0 and sqf(1+(z-i)*h) for z in I):
        return h/(1-i*h)
    return None

def cover(U,V,pair):
    for l,r in product(range(2),repeat=2):
        f,g=U[1+l],V[1+r]
        d=sc(pair[0]*pair[1]*(U[0] if l else 1)*(V[0] if r else 1))
        A,B,G=mixed(f,g,d)
        if zero(A,B): return l,r,f,g,d,A,B,G
    return None
@lru_cache(None)
def local_sides(c,f,g,res,p,M):
    def val(h,u,v): return ((h[0]*u+h[1]*v)*u+h[2]*v*v)%M
    R={x*x%M for x in range(M)}
    D=[(d,sc(c*d)) for d in ds(c*res)]
    result=[]
    for u,v in [(z,1) for z in range(M)]+[(1,z) for z in range(0,M,p)]:
        a,b=val(f,u,v),val(g,u,v)
        result.append([d for d,e in D if d*a%M in R and e*b%M in R])
    return result
def pairs(U,V):
    S=set(product(ds(U[0]*U[3]),ds(V[0]*V[3])))
    for p,M in ((2,256),(3,243),(5,125),(7,49),(11,121),(13,169),(17,17),(19,19),(23,23),(29,29),(31,31),(37,37)):
        left=local_sides(*U,p,M);right=local_sides(*V,p,M)
        S.intersection_update(set().union(*(set(product(a,b)) for a,b in zip(left,right))))
        if len(S)<=1: break
    return sorted(S)

stats=Counter();resolved={}; details={}
for I in sorted(models|short,key=lambda I:(I not in models,I[-1],I)):
    for base,U,V in charts(I):
        stats["charts"]+=1
        # The point at infinity in the conic chart is a constant solution.
        # If its twist cannot be finished, this chart alone cannot certify I.
        mandatory=(sc(U[1][0]),sc(V[1][0]))
        if cover(U,V,mandatory) is None: continue
        stats["mandatory covered"]+=1
        S=pairs(U,V)
        assert mandatory in S
        cert=[]; slopes=set()
        for pair in S:
            sol=cover(U,V,pair)
            if sol is None: break
            l,r,f,g,d,A,B,G=sol
            cert.append((pair,l,r,d,A,B,G,zero(A,B)))
            for t in solve_t(f,g,d,A,B,G):
                h=normalized(I,base,t)
                if h is not None: slopes.add(h)
        else:
            resolved[I]=tuple(sorted(slopes));details[I]=(base,U,V,cert)
            print("COMPLETE",I,"base",base,"local pairs",len(S),"slopes",tuple(map(str,resolved[I])),flush=True)
            break

print("chart statistics",sorted(stats.items()),"resolved short / model",len(short&resolved.keys()),len(models&resolved.keys()))
print("model-killing placements",[(J,canon(J)) for J in combinations(P,5) if canon(J) in resolved])
if resolved:
    I=min(resolved,key=lambda I:(I not in models,I[-1],I))
    print("sample full certificate",I,details[I])
best=None;tests=0
for I,L in resolved.items():
    w=I[-1]
    for l0,h,rev in product(L,range(1,56//w+1),(0,1)):
        l=(-l0/(1+w*l0) if rev else l0)/h
        a,q=l.denominator**2,l.denominator*l.numerator
        for s in range(h*w-56,1):
            H=[(n,isqrt(a+(s+n)*q)) for n in range(57) if sq(a+(s+n)*q)]
            tests+=1
            if best is None or len(H)>best[0]: best=(len(H),I,a+s*q,q,H)
            if len(H)>=13:
                print("WIN at N=57, a,q,indices and roots",a+s*q,q,H)
                raise SystemExit
print("exact slope-window tests, best",tests,best)
```
