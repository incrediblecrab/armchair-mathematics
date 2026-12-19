```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod
from collections import Counter
import sympy as sp

P = (0,8,11,12,22,25,32,41,45,48,50,51,55)
def sq(x): return x >= 0 and isqrt(x)**2 == x
def sqf(x): return sq(x.numerator) and sq(x.denominator)
def canon(I):
    a=min(I); h=gcd(*(z-a for z in I))
    J=tuple(sorted((z-a)//h for z in I))
    return min(J,tuple(J[-1]-z for z in J[::-1]))
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sc(n):
    assert n
    return (1 if n>0 else -1)*prod(p for p,e in fac(n) if e%2)
@lru_cache(None)
def ds(n):
    D=[1]
    for p,_ in fac(n): D += [p*x for x in D]
    return tuple(s*x for x in D for s in (1,-1))

# Use the ratio U/V of two original roots, not the parameter on a
# three-hit conic. For each other k the integral binary quadratic
# H_k=(j-i)((k-i)U²+(j-k)V²) must be a square. Two split extras
# give four rational linear factors, with separately bounded twists.
@lru_cache(None)
def forms(i,j,k):
    A=(j-i)*(k-i); C=(j-i)*(j-k)
    if not sq(-A*C): return (A,0,C)
    r=F(isqrt(-A*C),abs(A)); m,n=r.numerator,r.denominator
    assert A%n**2==0 and -(A//n**2)*m*m==C
    c=A//n**2
    return c,(n,-m),(n,m),ds(c*2*n*m)

def charts(I):
    for i,j in combinations(I,2):
        H=[forms(i,j,k) for k in I if k!=i and k!=j]
        V=[v for v in H if len(v)==4]
        if len(V)>=2:
            yield i,j,V,[v for v in H if len(v)==3]

@lru_cache(None)
def qm(p,M):
    return ({v*v%M for v in range(M)},
            tuple((v*v%M,pow(v,4,M)) for v in range(M)),
            tuple((v*v%M,pow(v,4,M)) for v in range(0,M,p)))
@lru_cache(None)
def qok(p,M,d,A,c):
    R,U,V=qm(p,M)
    return (any((d*y+A*x+c)%M in R for x,y in U) or
            any((c*y+A*x+d)%M in R for x,y in V))
@lru_cache(None)
def alpha(A,B):
    mods=[]
    for p,_ in fac(2*B*(A*A-4*B)):
        M=p
        while M<=1024:
            mods.append((M,p)); M*=p
    mods.sort()
    out=[]
    for d in ds(B):
        c=B//d
        if sq(d) or sq(c):
            out.append(d); continue
        if d<0 and c<0 and (A<=0 or A*A<4*B): continue
        if all(qok(p,M,d%M,A%M,c%M) for M,p in mods): out.append(d)
    return tuple(sorted(out))
@lru_cache(None)
def cert(A,B):
    L=alpha(A,B)
    if len(L)>4: return None
    R=alpha(-2*A,A*A-4*B)
    return (L,R) if len(L)*len(R)==4 else None

def mult(f,g):
    a,b=f;c,d=g
    return a*c,a*d+b*c,b*d
def options(V,H,tw):
    lines=[]
    for (c,f,g,_),d in zip(V,tw):
        lines.extend([(f,d),(g,sc(c*d))])
    for n,m in combinations(range(len(lines)),2):
        f,df=lines[n];g,dg=lines[m]
        rest=[z for z in range(len(lines)) if z not in (n,m)]
        Q=[(h,1) for h in H]
        for s,t in combinations(rest,2):
            # One choice of distinguished pair suffices for four lines.
            if (n,m)!=tuple(sorted((n,m,s,t)))[:2]: continue
            l,dl=lines[s]; k,dk=lines[t]
            Q.append((mult(l,k),dl*dk))
        for h,dh in Q:
            # Write X=f(U,V), Y=g(U,V). In these coordinates the
            # quartic is twist*X*Y*(e X²+b X Y+c Y²), up to a square.
            a,b=f;j,k=g
            def evalh(u,v): return (h[0]*u+h[1]*v)*u+h[2]*v*v
            e=evalh(k,-j); c=evalh(-b,a)
            mid=evalh(k-b,a-j)-e-c
            twist=sc(df*dg*dh)
            A=twist*mid; B=twist**2*e*c
            assert B and A*A!=4*B
            G=1
            for p,ex in fac(B):
                while ex>=4 and A%(G*G*p*p)==0:
                    ex-=4;G*=p
            A//=G**2; B//=G**4
            if cert(A,B):
                return f,g,h,twist,e,A,B,G,cert(A,B)
    return None

@lru_cache(None)
def xlist(A,B):
    # On a rank-zero model 9*x and 9*B/x are integral by Nagell-Lutz
    # after changing abscissa to 9*x+3*A. Zero and infinity would
    # mean one of the selected linear factors vanishes.
    return tuple(x for k in sp.divisors(abs(81*B)) for s in (1,-1)
                 if sqf((x:=F(s*int(k),9))*(x*x+A*x+B)))
def slopes(I,i,j,C):
    f,g,_,twist,e,A,B,G,_=C
    out=set()
    for x in xlist(A,B):
        z=x*G**2/(twist*e)
        den=f[0]-z*g[0]
        if not den: continue
        r=(z*g[1]-f[1])/den
        v=(r*r-1)/(j-i)
        if v and all((y:=1+(k-i)*v)>0 and sqf(y) for k in I):
            out.add(v/(1-i*v))
    return out

@lru_cache(None)
def projective(p,M):
    R={x*x%M for x in range(M)}
    reps=[1,3,5,7] if p==2 else [1,next(x for x in range(2,p) if pow(x,(p-1)//2,p)!=1)]
    return R,reps,[(u,1) for u in range(M)]+[(1,v) for v in range(0,M,p)]
def twists(V,H):
    S=set(product(*(z[3] for z in V)))
    for p,M in ((2,256),(3,243),(5,125),(7,49),(11,121),(13,169),(17,17),(19,19),(23,23),(29,29),(31,31),(37,37)):
        R,units,pts=projective(p,M)
        active=[{z[h] for z in S} for h in range(len(V))]
        good=set()
        for u,v in pts:
            if any(((a*u+b*v)*u+c*v*v)%M not in R for a,b,c in H): continue
            # Unlike quadratic factors, a linear factor picks up a
            # common unit when normalizing projective coordinates.
            for eta in units:
                sides=[]
                for idx,(c,f,g,_) in enumerate(V):
                    a=eta*(f[0]*u+f[1]*v)%M
                    b=eta*(g[0]*u+g[1]*v)%M
                    sides.append([d for d in active[idx] if d*a%M in R and sc(c*d)*b%M in R])
                good.update(product(*sides))
        S &= good
    return sorted(S)

short4={(0,1,4,9),(0,1,9,16)}
for u,vv in {1:(2,3,4,5,6,8,9,13,15,16),2:(3,7,11,13,15),3:(4,5,7,8,11),
             4:(5,7,9),5:(6,8,11,12,13),6:(11,),7:(8,9),8:(9,)}.items():
    short4.update((0,u,v,u+v) for v in vv)
known={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
       (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18)}
short={canon((0,*c)) for c in combinations(range(1,19),4)}
short={I for I in short-known if not any(canon(J) in short4 for J in combinations(I,4))}
model={canon(J) for J in combinations(P,5)}
todo=sorted((I for I in short|model if any(charts(I))),key=lambda I:(I not in model,I[-1],I))
print("root-ratio double-split unresolved classes: short, in model",sum(I in short for I in todo),sum(I in model for I in todo),flush=True)
stats=Counter(); done={}; details={}
for I in todo:
    for i,j,V,H in charts(I):
        stats["charts"]+=1
        mandatory=tuple(sc(sum(f)) for _,f,g,_ in V) # U=V=1
        if options(V,H,mandatory) is None: continue
        stats["constant twist covered"]+=1
        S=twists(V,H); assert mandatory in S
        K=[]; L=set()
        for tw in S:
            sol=options(V,H,tw)
            if sol is None: break
            K.append((tw,sol)); L.update(slopes(I,i,j,sol))
        else:
            done[I]=tuple(sorted(L)); details[I]=(i,j,V,H,K)
            print("COMPLETE",I,"base",i,j,"twists",len(S),"slopes",tuple(map(str,done[I])),flush=True)
            break
print("charts",dict(stats),"new short / model",len(done.keys()&short),len(done.keys()&model))
print("model placements killed",[(J,canon(J)) for J in combinations(P,5) if canon(J) in done])
if done:
    ex=next(iter(done)); print("sample certificate: seed, base, factors, twists and rank bounds",ex,details[ex])
tests=0; best=None
for I,L in done.items():
    w=I[-1]
    for l0,h,rev in product(L,range(1,56//w+1),(False,True)):
        l=(-l0/(1+w*l0) if rev else l0)/h
        a,q=l.denominator**2,l.denominator*l.numerator
        for s in range(h*w-56,1):
            H=[(n,isqrt(a+(s+n)*q)) for n in range(57) if sq(a+(s+n)*q)]
            tests+=1
            if best is None or len(H)>best[0]: best=len(H),I,a+s*q,q,H
            if len(H)>=13:
                print("WIN at 57 vs 12: a,q,indices and roots",a+s*q,q,H); raise SystemExit
print("exact window checks; largest count",tests,best)
```
