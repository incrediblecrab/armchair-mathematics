```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
from time import monotonic
import sympy as sp

# Complete the remaining turn-11 split-cover targets, prioritizing those
# occurring in surviving SAT models. A work limit never produces a SAT cut.
targets=[
 ((0,2,12,20,27),(2,12,27)), ((0,2,23,32,48),(2,23,32)),
 ((0,7,13,31,52),(13,31,52)), ((0,20,24,27,56),(0,24,56)),
 ((0,1,2,5,8),(2,5,8)), ((0,1,4,10,12),(1,4,10)),
 ((0,2,3,6,12),(3,6,12)), ((0,3,6,8,15),(0,6,15)),
 ((0,1,2,10,18),(2,10,18)), ((0,2,9,10,18),(2,10,18)),
 ((0,3,8,12,18),(3,8,18)), ((0,4,8,13,18),(8,13,18)),
 ((0,5,9,10,18),(0,5,10))]
survivors=[
 (0,3,10,13,25,29,33,36,44,50,54,55,56),
 (0,3,5,15,22,26,29,35,49,51,54,55,56),
 (0,2,10,16,19,29,32,36,44,51,54,55,56),
 (0,1,3,9,20,22,27,31,40,44,46,53,56)]
t=sp.Symbol("t")
def poly(f): return f[0]*t*t+f[1]*t+f[2]
def sq(n): return n>=0 and isqrt(n)**2==n
def sqf(z): return sq(z.numerator) and sq(z.denominator)
def clog(n): return (n-1).bit_length()
def ceil(z): return -((-z.numerator)//z.denominator)
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sc(n):
    assert n
    d=1 if n>0 else -1
    for p,e in fac(n):
        if e%2: d*=p
    return d
@lru_cache(None)
def divs(n):
    ds=[1]
    for p,e in fac(n): ds += [p*d for d in ds]
    return [s*d for d in ds for s in (-1,1)]
def disc(f): return f[1]**2-4*f[0]*f[2]
def canon(J):
    a=J[0]; g=gcd(*(z-a for z in J))
    U=tuple((z-a)//g for z in J)
    return min(U,tuple(U[-1]-z for z in U[::-1]))
@lru_cache(None)
def factors(v,w,z):
    c,L=sp.factor_list(sp.Poly((v*t*t-w)**2+4*z*t*(t-1)*(w-v*t),t))
    assert all(e==1 for f,e in L)
    Q=[tuple(map(int,f.all_coeffs())) for f,e in L]
    def mul(f,g): return f[0]*g[0],f[1]*g[0]+f[0]*g[1],f[1]*g[1]
    groups=[Q] if len(Q)==2 else [(mul(Q[0],Q[j]),mul(*[Q[k] for k in (1,2,3) if k!=j])) for j in (1,2,3)]
    return [(int(c),f,g,int(sp.resultant(poly(f),poly(g),t))) for f,g in groups]
@lru_cache(None)
def side(U,p,M):
    c,f,g,r=U
    ds=[(d,sc(c*d)) for d in divs(c*r)]
    R={x*x%M for x in range(M)}
    out=[]
    for u,v in [(s,1) for s in range(M)]+[(1,s) for s in range(0,M,p)]:
        a,b=[((h[0]*u+h[1]*v)*u+h[2]*v*v)%M for h in (f,g)]
        out.append([d for d,e in ds if d*a%M in R and e*b%M in R])
    return out
def localpairs(U,V):
    S=set(product(divs(U[0]*U[3]),divs(V[0]*V[3])))
    for p,M in ((2,256),(3,243),(5,125),(7,49),(11,121),(13,169),(17,17),(19,19),(23,23),(29,29),(31,31)):
        good=set()
        for a,b in zip(side(U,p,M),side(V,p,M)): good.update(product(a,b))
        S &= good
    return sorted(S)

@lru_cache(None)
def chart(p,M):
    return ({x*x%M for x in range(M)},
            [(x*x%M,pow(x,4,M)) for x in range(M)],
            [(x*x%M,pow(x,4,M)) for x in range(0,M,p)])
@lru_cache(None)
def ok(p,M,d,A,c):
    R,U,V=chart(p,M)
    return any((d*y+A*x+c)%M in R for x,y in U) or any((c*y+A*x+d)%M in R for x,y in V)
@lru_cache(None)
def alpha(A,B):
    mods=[]
    for p,_ in fac(2*B*(A*A-4*B)):
        M=p
        while M<=512: mods.append((M,p)); M*=p
    mods.sort(); out=[]
    for d in divs(B):
        c=B//d
        if d<0 and c<0 and (A<=0 or A*A<4*B): continue
        if sq(d) or sq(c) or all(ok(p,M,d%M,A%M,c%M) for M,p in mods): out.append(d)
    return tuple(sorted(out))
def bounds(E):
    A,B=E
    return alpha(A,B),alpha(-2*A,A*A-4*B)
def maps(U,V,tw):
    Q=(U[1],U[2],V[1],V[2])
    s=(tw[0],sc(U[0]*tw[0]),tw[1],sc(V[0]*tw[1]))
    groups={}
    for i,j in combinations(range(4),2):
        f,g=Q[i],Q[j]; d=sc(s[i]*s[j])
        c=d*disc(g)
        A=-2*d*(f[1]*g[1]-2*f[0]*g[2]-2*f[2]*g[0])
        B=d*d*disc(f)*disc(g); D=A*A-4*B
        roots=[0]+([(-A+sg*isqrt(D))//2 for sg in (-1,1)] if sq(D) else [])
        opt=[]
        for r in roots:
            a=A+3*r; b=B+2*A*r+3*r*r; G=1
            for p,e in fac(b):
                while e>=4 and a%(G*G*p*p)==0: G*=p; e-=4
            opt.append(((a//G**2,b//G**4),r,G))
        E,r,G=min(opt)
        num=tuple(c*x-r*y for x,y in zip(f,g)); den=tuple(G*G*y for y in g)
        z=gcd(*num,*den)
        groups.setdefault(E,[]).append((tuple(x//z for x in num),tuple(y//z for y in den)))
    for E,L in sorted(groups.items()):
        if len(L)>=2:
            a,b=bounds(E)
            if len(a)*len(b)<=8: return E,*L[:2]
    return None

def cubic(E,x): return x*(x*x+E[0]*x+E[1])
def lift(E,x):
    x=F(x); z=cubic(E,x)
    if sqf(z): return x,F(isqrt(z.numerator),isqrt(z.denominator))
def add(E,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u and y==-v: return None
    A,B=E
    m=(3*x*x+2*A*x+B)/(2*y) if x==u else (y-v)/(x-u)
    z=m*m-A-x-u
    return z,m*(x-z)-y
def mult(E,n,P):
    T=None
    while n:
        if n&1: T=add(E,T,P)
        n//=2
        if n: P=add(E,P,P)
    return T
@lru_cache(None)
def tors(E):
    A,B=E; ann=120
    for p in (7,11,13,17,19,23,29,31):
        if B*(A*A-4*B)%p==0: continue
        R={x*x%p for x in range(1,p)}
        n=1+sum(1 if cubic(E,x)%p==0 else 2 if cubic(E,x)%p in R else 0 for x in range(p))
        ann=gcd(ann,n) # p>5 does not divide 120; reduction suffices.
    T={None,(F(0),F(0))}
    for v in sp.divisors(81*abs(B)):
        for s in (-1,1):
            P=lift(E,F(s*int(v),9))
            if P and mult(E,ann,P) is None: T.update((P,(P[0],-P[1])))
    return tuple(sorted(T,key=str))

def enclosure(coefs,l,r):
    a=b=coefs[0]
    for c in coefs[1:]:
        vals=(a*l,a*r,b*l,b*r); a,b=min(vals)+c,max(vals)+c
    return max(0,a,-b)
@lru_cache(None)
def constants(E):
    A,B=E; U=max((1+abs(B))**2,4*(1+abs(A)+abs(B))); D=1
    for p,_ in fac(2*B*(A*A-4*B)):
        R=[0]; M=1
        while R:
            MM=M*p
            R=[x for r in R for j in range(p) if ((x:=r+j*M)**2-B)**2%MM==0 and 4*cubic(E,x)%MM==0]
            if R: D*=p
            M=MM
    # Certify max(|F|,|G|)/H^4 >= 1/V at the real place. If B>0
    # the duplication numerator alone no longer provides that bound.
    V=1
    if B>0:
        for f,g in [((1,0,-B),(4,4*A,4*B,0)),((-B,0,1),(4*B,4*A,4,0))]:
            stack=[(F(-1),F(1),0)]
            while stack:
                l,r,k=stack.pop()
                low=max(enclosure(f,l,r)**2,enclosure(g,l,r))
                if low>=1 or (low and k>=7): V=max(V,ceil(1/low))
                else:
                    assert k<80
                    m=(l+r)/2; stack.extend([(l,m,k+1),(m,r,k+1)])
    return D*V,U
@lru_cache(None)
def height(E,x,n):
    A,B=E; D,U=constants(E)
    for _ in range(n):
        if x is None: break
        a,b=x.numerator,x.denominator
        den=4*a*b*(a*a+A*a*b+B*b*b)
        x=F((a*a-B*b*b)**2,den) if den else None
    H=1 if x is None else max(abs(x.numerator),x.denominator)
    return F(3*(H.bit_length()-1)-clog(D),3*4**n),F(3*clog(H)+clog(U),3*4**n)
def small(E,cap):
    A,B=E
    for d in divs(B):
        for j in range(1,isqrt(cap//abs(d))+1):
            a=d*j*j
            for v in range(1,isqrt(cap)+1):
                if gcd(a,v)!=1: continue
                b=v*v; y=a*(a*a+A*a*b+B*b*b)
                if sq(y): yield F(a,b),F(isqrt(y),v**3)
Gcache={}
def generator(E,hints):
    if E in Gcache: return Gcache[E]
    T=tors(E)
    pool={P for x in hints if x is not None and (P:=lift(E,x)) and P not in T}
    pool.update(P for P in small(E,384) if P not in T)
    if not pool: return None
    D,U=constants(E)
    upper=min(height(E,P[0],3)[1] for P in pool)
    cap=1<<ceil(upper/4+F(clog(D),3))
    if cap>180000: return None
    pool.update(P for P in small(E,cap) if P not in T)
    for depth in (3,4,5):
        lo=min(height(E,P[0],depth)[0] for P in pool)
        G=min(pool,key=lambda P:(height(E,P[0],depth)[1],P))
        L,H=height(E,G[0],depth)
        if lo>0 and H<4*lo:
            Gcache[E]=G,L
            print("GENERATOR E,alpha bounds,Dreal*gcd/U,cap,pool,G,height interval",
                  E,bounds(E),(D,U),cap,len(pool),G,(L,H),flush=True)
            return G,L

def evalmap(m,u,v):
    a,b=[(p[0]*u+p[1]*v)*u+p[2]*v*v for p in m]
    return F(a,b) if b else None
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
    for T in tors(E):
        if T is None: expr=z-x
        else:
            u,y=T; ts.update(inverse(m1,u))
            if not y: expr=(z-u)*(x-u)-(3*u*u+2*A*u+B)
            else: expr=((z+A+x+u)*(x-u)**2-cubic(E,x)-y*y)**2-4*cubic(E,x)*y*y
        f=sp.Poly(sp.cancel(expr).as_numer_denom()[0],t,domain=sp.QQ)
        if f.is_zero: return None
        ts.update(F(int(h.p),int(h.q)) for h in sp.polys.polytools.ground_roots(f))
    return ts
def exhaust(E,m1,m2,v,w):
    T=tors(E); a,b=bounds(E)
    if len(a)*len(b)==4:
        return set().union(*(inverse(m1,P[0]) for P in T if P)),("rank zero",)
    hints=[evalmap(m,u,vv) for m in (m1,m2) for u,vv in ((0,1),(1,1),(w,v),(1,0))]
    info=generator(E,hints)
    if not info: return None
    G,low=info; D,U=constants(E)
    a,b=sizes(m1); c,d=sizes(m2)
    C=clog(max(a*d,b*c))+F(clog(D)+clog(U),3)
    z=(C/low+1)/2; M=z.numerator//z.denominator
    if M>100: return None
    ts=equal(E,m1,m2)
    if ts is None: return None
    eq=len(ts); R=None
    for _ in range(M+1):
        for V in T:
            W=add(E,R,V)
            if W: ts.update(inverse(m1,W[0]))
        R=add(E,R,G)
    return ts,(C,M,eq,len(ts))
def slope(t0,I,i,v,w):
    den=v*t0*t0-w
    if not den: return None
    h=4*t0*(t0-1)*(w-v*t0)/den**2
    if h and all((z:=1+(j-i)*h)>0 and sqf(z) for j in I): return h/(1-i*h)

done={}; start=monotonic(); tests=0; best=None
bench=[(n,isqrt(1+24*n)) for n in range(57) if sq(1+24*n)]
assert len(bench)==12
for I,(i,j,k) in targets:
    if monotonic()-start>225: break
    v,w=j-i,k-i; z1,z2=sorted(set(I)-{i,j,k})
    for U,V in product(factors(v,w,z1-i),factors(v,w,z2-i)):
        pairs=localpairs(U,V); assert pairs
        choices=[maps(U,V,tw) for tw in pairs]
        if None in choices: continue
        ls=set(); cert=[]
        for opt in sorted(set(choices)):
            result=exhaust(*opt,v,w)
            if result is None: break
            ts,proof=result
            ls.update(z for p in ts if (z:=slope(p,I,i,v,w)) is not None)
            cert.append((opt[0],[tw for tw,choice in zip(pairs,choices) if choice==opt],proof))
        else:
            done[I]=sorted(ls)
            print("COMPLETE seed/base, twist groups and height certificates, nonconstant slopes",
                  I,(i,j,k),cert,tuple(map(str,done[I])),flush=True)
            for l0 in ls:
                for h,rev in product(range(1,56//I[-1]+1),(False,True)):
                    l=(-l0/(1+I[-1]*l0) if rev else l0)/h
                    a,q=l.denominator**2,l.denominator*l.numerator
                    for s in range(h*I[-1]-56,1):
                        H=[(n,isqrt(a+(s+n)*q)) for n in range(57) if sq(a+(s+n)*q)]
                        tests+=1
                        if best is None or len(H)>best[0]: best=len(H),I,a+s*q,q,H
                        if len(H)>=13:
                            print("WIN at 57: a,q,indices and roots,benchmark",a+s*q,q,H,bench)
                            raise SystemExit
            break
    if I not in done: print("NOT CERTIFIED",I,flush=True)
print("new complete lists",len(done),"remaining turn-11 targets",[I for I,b in targets if I not in done])
print("exact slope/window tests; largest count",tests,best)
for P in survivors:
    print("model; newly forbidden placements",P,[(J,canon(J)) for J in combinations(P,5) if canon(J) in done])
```
