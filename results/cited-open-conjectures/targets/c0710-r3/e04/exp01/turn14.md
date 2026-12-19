```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
import numpy as np
import sympy as sp

# Finish the outstanding split-cover target without a naive-height cap
# for a missing generator. Force denominator primes of x(nR) to get a
# universal positive canonical-height lower bound, then saturate by reduction.
I=(0,7,13,31,52)
i,j,k=13,31,52
v,w=j-i,k-i
t=sp.Symbol("t")
def sq(x): return x>=0 and isqrt(x)**2==x
def sqf(x): return sq(x.numerator) and sq(x.denominator)
def clog(n): return (n-1).bit_length()
def ceil(x): return -((-x.numerator)//x.denominator)
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sc(n):
    assert n
    z=1 if n>0 else -1
    for p,e in fac(n):
        if e%2: z*=p
    return z
def ds(n):
    S=[1]
    for p,_ in fac(n): S += [p*s for s in S]
    return tuple(s*d for d in S for s in (-1,1))
def poly(q): return q[0]*t*t+q[1]*t+q[2]
def val(q,u,b): return (q[0]*u+q[1]*b)*u+q[2]*b*b
def disc(f): return f[1]**2-4*f[0]*f[2]

D=v*t*t-w; K=4*t*(t-1)*(w-v*t)
extras=sorted(set(I)-{i,j,k})
def factor(z):
    c,L=sp.factor_list(sp.Poly(D**2+(z-i)*K,t))
    assert len(L)==2 and all(f.degree()==2 and e==1 for f,e in L)
    f,g=[tuple(map(int,q.all_coeffs())) for q,e in L]
    return int(c),f,g,int(sp.resultant(poly(f),poly(g),t))
U,V=map(factor,extras)
Q=(U[1],U[2],V[1],V[2])
tw=set(product(ds(U[0]*U[3]),ds(V[0]*V[3])))
def classes(z): return z[0],sc(U[0]*z[0]),z[1],sc(V[0]*z[1])
for p,M in ((2,256),(3,243),(5,125),(7,49),(11,121),(13,169),(17,17),(19,19),(23,23),(29,29),(31,31)):
    R={x*x%M for x in range(M)}
    pts=[(x,1) for x in range(M)]+[(1,x) for x in range(0,M,p)]
    values=[tuple(val(f,x,b)%M for f in Q) for x,b in pts]
    tw={z for z in tw if any(all(a*b%M in R for a,b in zip(cs,ff))
                              for cs in [classes(z)] for ff in values)}
print("seed/base/factors/local twists",I,(i,j,k),U,V,sorted(tw),flush=True)

@lru_cache(None)
def alpha(A,B):
    tests=[]
    for p,_ in fac(2*B*(A*A-4*B)):
        M=p
        while M<=512:
            tests.append((M,p,{x*x%M for x in range(M)})); M*=p
    tests.sort()
    out=[]
    for d in ds(B):
        c=B//d
        if d<0 and c<0 and (A<=0 or A*A<4*B): continue
        if sq(d) or sq(c) or all(any((d*x**4+A*x*x+c)%M in R for x in range(M)) or
                                 any((c*x**4+A*x*x+d)%M in R for x in range(0,M,p))
                                 for M,p,R in tests): out.append(d)
    return tuple(sorted(out))
def bounds(E):
    A,B=E
    return alpha(A,B),alpha(-2*A,A*A-4*B)
def map_pair(z):
    groups={}; s=classes(z)
    for l,r in combinations(range(4),2):
        f,g=Q[l],Q[r]; d=sc(s[l]*s[r]); c=d*disc(g)
        A=-2*d*(f[1]*g[1]-2*f[0]*g[2]-2*f[2]*g[0])
        B=d*d*disc(f)*disc(g); Delta=A*A-4*B
        roots=[0]+([(-A+sg*isqrt(Delta))//2 for sg in (-1,1)] if sq(Delta) else [])
        opt=[]
        for h in roots:
            a=A+3*h; b=B+2*A*h+3*h*h; G=1
            for p,e in fac(b):
                while e>=4 and a%(G*G*p*p)==0: G*=p; e-=4
            opt.append(((a//G**2,b//G**4),h,G))
        E,h,G=min(opt)
        num=tuple(c*a-h*b for a,b in zip(f,g)); den=tuple(G*G*b for b in g)
        scale=gcd(*num,*den)
        groups.setdefault(E,[]).append((tuple(a//scale for a in num),tuple(a//scale for a in den)))
    for E,M in sorted(groups.items()):
        if len(M)>=2:
            L,R=bounds(E)
            if len(L)*len(R)==8: return E,*M[:2]
    raise ArithmeticError(("no certified rank-at-most-one pair",z))
groups={}
for z in sorted(tw): groups.setdefault(map_pair(z),[]).append(z)
print("maps grouped by twists",groups,flush=True)

def cub(E,x): return x*(x*x+E[0]*x+E[1])
def lift(E,x):
    x=F(x); a=cub(E,x)
    if sqf(a): return x,F(isqrt(a.numerator),isqrt(a.denominator))
def add(E,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,z=Q
    if x==u and y==-z: return None
    A,B=E
    m=(3*x*x+2*A*x+B)/(2*y) if x==u else (z-y)/(u-x)
    h=m*m-A-x-u
    return h,m*(x-h)-y
def mul(E,n,P):
    assert n>=0
    S=None
    while n:
        if n&1: S=add(E,S,P)
        n//=2
        if n: P=add(E,P,P)
    return S
@lru_cache(None)
def order(E,p):
    A,B=E
    assert (2*B*(A*A-4*B))%p
    x=np.arange(p,dtype=np.int64)
    chi=np.full(p,-1,dtype=np.int8); chi[x*x%p]=1; chi[0]=0
    return p+1+int(chi[(x*((x*x+(A%p)*x+B%p)%p))%p].sum())
def red(P,p):
    if P is None or P[0].denominator%p==0: return None
    return tuple(a.numerator*pow(a.denominator,-1,p)%p for a in P)
def addp(E,P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,z=Q
    if x==u and (y+z)%p==0: return None
    A,B=E
    m=((3*x*x+2*A*x+B)*pow(2*y,-1,p) if x==u else (z-y)*pow(u-x,-1,p))%p
    h=(m*m-A-x-u)%p
    return h,(m*(x-h)-y)%p
def mulp(E,n,P,p):
    S=None
    while n:
        if n&1: S=addp(E,S,P,p)
        n//=2
        if n: P=addp(E,P,P,p)
    return S
@lru_cache(None)
def tors(E):
    A,B=E; ann=120
    for p in (7,11,13,17,19,23,29,31,37,41):
        if B*(A*A-4*B)%p: ann=gcd(ann,order(E,p))
    T={None,(F(0),F(0))}
    for n in sp.divisors(81*abs(B)):
        for s in (-1,1):
            P=lift(E,F(s*int(n),9))
            if P and mul(E,ann,P) is None: T.update((P,(P[0],-P[1])))
    return tuple(sorted(T,key=str))

def abs_lower(coeff,l,r):
    a=b=F(coeff[0])
    for c in coeff[1:]:
        vals=(a*l,a*r,b*l,b*r); a,b=min(vals)+c,max(vals)+c
    return max(0,a,-b)
@lru_cache(None)
def constants(E):
    A,B=E; D0=1
    for p,_ in fac(2*B*(A*A-4*B)):
        R=[0]; M=1
        while R:
            MM=M*p
            R=[x for r in R for j in range(p) if ((x:=r+M*j)**2-B)**2%MM==0 and 4*cub(E,x)%MM==0]
            if R: D0*=p
            M=MM
    V0=1
    if B>0:
        for f,g in [((1,0,-B),(4,4*A,4*B,0)),((-B,0,1),(4*B,4*A,4,0))]:
            stack=[(F(-1),F(1),0)]
            while stack:
                l,r,k=stack.pop(); low=max(abs_lower(f,l,r)**2,abs_lower(g,l,r))
                if low>=1 or (low and k>=8): V0=max(V0,ceil(1/low))
                else:
                    assert k<80
                    m=(l+r)/2; stack.extend([(l,m,k+1),(m,r,k+1)])
    return D0*V0,max((1+abs(B))**2,4*(1+abs(A)+abs(B)))
def height(E,x,n=4):
    A,B=E; D0,U0=constants(E)
    for _ in range(n):
        if x is None: break
        a,b=x.numerator,x.denominator
        den=4*a*b*(a*a+A*a*b+B*b*b)
        x=F((a*a-B*b*b)**2,den) if den else None
    h=1 if x is None else max(abs(x.numerator),x.denominator)
    return F(3*(h.bit_length()-1)-clog(D0),3*4**n),F(3*clog(h)+clog(U0),3*4**n)
def mapval(m,u,b):
    num,den=(val(f,u,b) for f in m)
    return F(num,den) if den else None
def universal_lower(E):
    # For every good p with #E(F_p)|n and every nontorsion R, nR
    # reduces to O, so x(nR) has denominator divisible by p^2.
    # No rank assumption or search-height cutoff is used here.
    A,B=E; D0,_=constants(E); H=[1]*8193; good=[]
    for p in map(int,sp.primerange(3,1200)):
        if B*(A*A-4*B)%p==0: continue
        m=order(E,p); good.append((p,m))
        for n in range(m,len(H),m): H[n]*=p*p
    b,n=max((F(3*(H[n].bit_length()-1)-clog(D0),3*n*n),n) for n in range(1,len(H)))
    assert b>0
    return b,n,[(p,m) for p,m in good if n%m==0]
def roots(poly0):
    f=sp.Poly(poly0,t,domain=sp.QQ)
    assert not f.is_zero
    return {F(int(x.p),int(x.q)) for x in sp.polys.polytools.ground_roots(f)}
def saturate(E,m1,m2):
    A,B=E; T=tors(E)
    pool={P for m in (m1,m2) for u,b in ((0,1),(1,1),(w,v),(1,0))
          if (x:=mapval(m,u,b)) is not None and (P:=lift(E,x)) and P not in T}
    for d in alpha(A,B):
        for j in range(1,isqrt(4096//abs(d))+1):
            for b in range(1,9):
                if gcd(d*j,b)==1 and (P:=lift(E,F(d*j*j,b*b))) and P not in T: pool.add(P)
    if not pool: return None
    S=min(pool,key=lambda P:(height(E,P[0])[1],P))
    low,n,orders=universal_lower(E)
    print("rank bounds, torsion, naive-height constants, universal lower and denominator certificate",
          bounds(E),T,constants(E),low,n,orders,flush=True)
    # First remove any actual rational halves modulo torsion.
    while True:
        halves=[]
        for T0 in T:
            x=add(E,S,T0)[0]
            for z in roots((t*t-B)**2-4*x*cub(E,t)):
                P=lift(E,z)
                if P and P not in T and add(E,P,P)[0]==x: halves.append(P)
        if not halves: break
        S=min(halves,key=lambda P:(height(E,P[0])[1],P))
    lo,hi=height(E,S[0])
    assert lo>0
    lim=isqrt((hi/low).numerator//(hi/low).denominator)
    # For odd ell not dividing |T|, testing S mod ell suffices. For
    # the remaining primes test all torsion shifts; allow different
    # good primes to exclude different shifts.
    pending={l:set(T if len(T)%l==0 else (None,)) for l in map(int,sp.primerange(3,lim+1))}
    cert=[]
    for p in map(int,sp.primerange(3,25000)):
        if not pending: break
        if B*(A*A-4*B)%p==0: continue
        m=order(E,p)
        for l in list(pending):
            if m%l: continue
            for T0 in list(pending[l]):
                V0=addp(E,red(S,p),red(T0,p),p)
                if mulp(E,m//l,V0,p) is not None:
                    pending[l].remove(T0); cert.append((l,p,m))
            if not pending[l]: del pending[l]
    print("generator candidate, canonical interval, possible index <=",S,(lo,hi),lim,
          "odd-prime saturation witnesses",cert,"unexcluded primes",sorted(pending),flush=True)
    if not pending: return S,lo

def inverse(m,x):
    a,b,c=[x.denominator*p-x.numerator*q for p,q in zip(*m)]
    if not a:
        assert b or c
        return {F(-c,b)} if b else set()
    d=b*b-4*a*c
    return {F(-b+s*isqrt(d),2*a) for s in (-1,1)} if sq(d) else set()
def sizes(m):
    p,q=m; M=sp.Matrix([(*p,0),(0,*p),(*q,0),(0,*q)])
    assert M.det()
    adj=M.adjugate()
    return max(sum(map(abs,p)),sum(map(abs,q))),int(max(sum(abs(adj[i,j]) for j in range(4)) for i in range(4)))
def equal(E,m1,m2):
    A,B=E; x=poly(m1[0])/poly(m1[1]); z=poly(m2[0])/poly(m2[1])
    ts=set()
    for T0 in tors(E):
        if T0 is None: expr=z-x
        else:
            u,y=T0; ts.update(inverse(m1,u))
            if not y: expr=(z-u)*(x-u)-(3*u*u+2*A*u+B)
            else: expr=((z+A+x+u)*(x-u)**2-cub(E,x)-y*y)**2-4*cub(E,x)*y*y
        ts.update(roots(sp.cancel(expr).as_numer_denom()[0]))
    return ts
def exhaust(E,m1,m2,G,low):
    A,B=E; D0,U0=constants(E)
    a,b=sizes(m1); c,d=sizes(m2)
    C=clog(max(a*d,b*c))+F(clog(D0)+clog(U0),3)
    z=(C/low+1)/2; nmax=z.numerator//z.denominator
    ts=equal(E,m1,m2); eq=len(ts); T=tors(E)
    candidates=set(product(range(nmax+1),range(len(T))))
    # Sieve only within the proven coefficient bound. Modulo a good
    # prime where both map coordinates vanish, skip the prime entirely.
    for p in map(int,sp.primerange(7,272)):
        if B*(A*A-4*B)%p==0: continue
        images=set(); R={x*x%p for x in range(p)}
        for u,b0 in [(x,1) for x in range(p)]+[(1,0)]:
            aa,bb=[val(f,u,b0)%p for f in m1]
            if aa==bb==0: break
            DD=(v*u*u-w*b0*b0)**2
            KK=4*u*b0*(u-b0)*(w*b0-v*u)
            if all((DD+(s-i)*KK)%p in R for s in extras):
                images.add(aa*pow(bb,-1,p)%p if bb else None)
        else:
            keep=set()
            for n,j in candidates:
                P=addp(E,mulp(E,n,red(G,p),p),red(T[j],p),p)
                if (P[0] if P is not None else None) in images: keep.add((n,j))
            candidates=keep
    for n,j in sorted(candidates):
        P=add(E,mul(E,n,G),T[j])
        if P: ts.update(inverse(m1,P[0]))
    print("height difference bound, max unequal coefficient, pairs after sieve, equal/all t counts",
          C,nmax,sorted(candidates),eq,len(ts),flush=True)
    return ts

gens={}; slopes=set()
for (E,m1,m2),zs in groups.items():
    if E not in gens: gens[E]=saturate(E,m1,m2)
    if gens[E] is None:
        print("NOT CERTIFIED: no primitive generator established",E); raise SystemExit
    for a0 in exhaust(E,m1,m2,*gens[E]):
        den=v*a0*a0-w
        if not den: continue
        h=4*a0*(a0-1)*(w-v*a0)/den**2
        if h and all((z:=1+(s-i)*h)>0 and sqf(z) for s in I):
            slopes.add(h/(1-i*h))
print("COMPLETE seed, positive-term nonconstant slopes",I,tuple(map(str,sorted(slopes))))
bench=[(n,isqrt(1+24*n)) for n in range(57) if sq(1+24*n)]
assert len(bench)==12
tests=0; best=None; W=I[-1]
for l0,h,rev in product(sorted(slopes),range(1,56//W+1),(0,1)):
    l=(-l0/(1+W*l0) if rev else l0)/h
    a,q=l.denominator**2,l.denominator*l.numerator
    for s in range(h*W-56,1):
        H=[(n,isqrt(a+(s+n)*q)) for n in range(57) if sq(a+(s+n)*q)]
        tests+=1
        if best is None or len(H)>best[0]: best=len(H),a+s*q,q,H
        if len(H)>=13:
            print("WIN at 57, a,q,index/root list, benchmark",a+s*q,q,H,bench); raise SystemExit
P=(0,1,3,9,20,22,27,31,40,44,46,53,56)
print("window checks, best, excluded placements in turn-9 witness 10",tests,best,
      [J for rev in (0,1) for s in range(57-W)
       if set(J:=tuple(sorted(s+(W-x if rev else x) for x in I)))<=set(P)])
```
