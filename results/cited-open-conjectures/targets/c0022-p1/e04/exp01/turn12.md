```python
from collections import Counter
import sympy as S

# Remove BOTH the valency and order caps for bipartite antipodal covers at
# small diameter. Write p=theta1/k, t=u2. Bipartiteness forces
# t=(k*p^2-1)/(k-1). For j=3 we only need d>=11, so u4>0.
# With s=c2/k, shell 3 gives p*u3 >= (c3/k)*t >= s*t.
# Shell 2 gives p*t=s*p+(1-s)*u3 <= s*p+u3. Eliminating s yields
# u3 >= p*t^2/(p^2+t) >= p^3/2-p/(k-1), since 0<t<=p^2.
# For higher valency these bounds increase, at every p in (0,1).
x=S.symbols("x")
def P(f): return S.Poly(f,x,domain=S.QQ)
X,one=P(x),P(1)
def positive(f):
    return f.eval(0)>0 and f.eval(1)>0 and f.count_roots(0,1)==0
def cutoff(d,r,j):
    E,I=(d-1)**2,(d-j)**2
    for k in range(3,513):
        U=(k*X**2-1).mul_ground(S.Rational(1,k-1)) if j==2 else (
            X**3*S.Rational(1,2)-X*S.Rational(1,k-1))
        if positive(E*(r-1+U)-I*(r-1+X)): return k
    raise AssertionError((d,r,j))

def cases(d,r):
    # Strictly beating R_d requires this integer inequality since u_j>0.
    J=[j for j in range(2,(d+1)//2) if r*(d-j)**2>(r-1)*d*d]
    assert all(j in (2,3) for j in J)
    return {j:cutoff(d,r,j) for j in J}

def half_arrays(d,r,k):
    m=d//2
    def rec(c,sizes,fac):
        h=len(c)
        if 2*h==d:
            opts=(k//r,) if k%r==0 else ()
        else:
            opts=range(c[-1],k//r+1)
        for v in opts:
            if v<c[-1]: continue
            size,rem=divmod(sizes[-1]*(k-c[-1]),v)
            if rem or (2*h==d and size%r): continue
            f=fac[-1]*v
            if any(f%(fac[i]*fac[h-i]) for i in range(1,h//2+1)): continue
            C=c+(v,)
            if h<m:
                yield from rec(C,sizes+(size,),fac+(f,))
            else:
                if d%2:
                    if (k-v)%(r-1): continue
                    full=C+((k-v)//(r-1),)+tuple(k-z for z in reversed(c))
                else:
                    full=C+tuple(k-z for z in reversed(c))
                assert len(full)==d+1
                if any(a>b for a,b in zip(full,full[1:])): continue
                yield full
    yield from rec((0,1),(1,k),(1,1))

# Avoid polynomial factorization for arrays whose theta1 cannot enter the
# reversal region. On the first half, u_0,...,u_{m-1} are positive. At
# even d the boundary is u_m=0. At odd d it is u_{m+1}=-u_m/(r-1).
# Hence theta1 is the LARGEST eigenvalue of this symmetrizable half matrix.
# Compare it to dyadic numbers by Sylvester's criterion, entirely in Z.
DEN=1<<18
def theta_interval(c,r):
    k,d=c[-1],len(c)-1
    m=d//2
    def above(z):
        old,cur=0,1
        for i in range(m+(d%2)):
            diag=-c[m+1] if d%2 and i==m else 0
            old,cur=cur,(z-diag*DEN)*cur-((k-c[i-1])*c[i]*DEN**2 if i else 0)*old
            if cur<=0: return False
        return True
    lo,hi=0,k*DEN+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if above(mid): hi=mid
        else: lo=mid
    return lo,hi

def possibly_beats(c,r,J):
    # Positivity of the two comparison polynomials is necessary. Use an
    # upper bound on p and lower bounds on u_j; test by cross multiplication.
    k,d=c[-1],len(c)-1
    lo,hi=theta_interval(c,r)
    pd=k*DEN
    tlo,td=lo*lo-k*DEN*DEN,k*(k-1)*DEN**2
    out=[]
    for j in J:
        if j==2:
            ul,ud=tlo,td
        else:
            # u3=p*(k*t-c2)/(k-c2); use interval-safe multiplication even
            # when the lower endpoint of the second factor is negative.
            v=k*tlo-c[2]*td
            ul,ud=min(lo*v,hi*v),pd*td*(k-c[2])
        I=(d-j)**2
        if I*r*ud <= d*d*((r-1)*ud+ul): continue
        if I*((r-1)*pd+hi)*ud <= (d-1)**2*((r-1)*ud+ul)*pd: continue
        out.append(j)
    return out

def full_check(c,r,J,counts):
    k,d=c[-1],len(c)-1
    b=tuple(k-v for v in c)
    sizes=[1]
    for i in range(d):
        sz,rem=divmod(sizes[-1]*b[i],c[i+1])
        if rem: return
        sizes.append(sz)
    # Exact distance matrices as shell quotients; no fixed-width arithmetic.
    n=d+1
    old=S.eye(n)
    L=S.Matrix(n,n,lambda i,j:b[i] if j==i+1 else c[i] if j==i-1 else 0)
    M=L
    for i in range(1,d):
        v=L*M-b[i-1]*old
        if any(z<0 or z%c[i+1] for z in v): return
        old,M=M,v/c[i+1]
    assert L*M==b[d-1]*old
    counts["passed intersections in possible reversal region"]+=1
    char=P(L.charpoly(x).as_expr()); tail=sum(sizes)*P(L[1:,1:].charpoly(x).as_expr())
    der=char.diff()
    fac=char.factor_list()[1]
    for f,mul in fac:
        assert mul==1
        g,v=tail.rem(f),der.rem(f)
        mult=g.LC()/v.LC()
        if not mult.is_Integer or mult<=0 or g!=mult*v: return
    counts["passed multiplicities in possible reversal region"]+=1
    ints=char.intervals(eps=S.Rational(1,10**15))
    assert len(ints)==n and ints[-1]==((k,k),1)
    (lo,hi),_=ints[-2]
    h=X-lo if lo==hi else next(f for f,_ in fac if f.count_roots(lo,hi))
    u=[one,X.mul_ground(S.Rational(1,k)).rem(h)]
    for i in range(1,d):
        u.append(((X*u[i]-c[i]*u[i-1]).mul_ground(S.Rational(1,b[i]))).rem(h))
    def sign(v):
        nonlocal lo,hi
        v=v.rem(h)
        if v.is_zero: return 0
        while True:
            l=t=S.Integer(0)
            for coeff in v.all_coeffs():
                g=l*lo,l*hi,t*lo,t*hi
                l,t=min(g)+coeff,max(g)+coeff
            if l>0:return 1
            if t<0:return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    for j in J:
        i=d-j
        sg=tuple(sign(i*i*(one-u[e])-e*e*(one-u[i])) for e in (d-1,d))
        print("surviving array",c,"r",r,"interior",i,"signs",sg,flush=True)
        if sg==(1,1): counts["strict array reversal"]+=1

for d in range(7,13):
    for r in range(2,(d*d-1)//(4*(d-1))+1):
        bounds=cases(d,r)
        print("d,r",d,r,"offset j : first uniformly excluded valency",bounds,flush=True)
        if d==12: continue  # Print the rigorous remaining bound for the next run.
        stats=Counter()
        for k in range(3,max(bounds.values(),default=3)):
            J=[j for j,K in bounds.items() if k<K]
            for c in half_arrays(d,r,k):
                stats["uncapped integral half arrays"]+=1
                possible=possibly_beats(c,r,J)
                if possible:
                    stats["possible reversal before feasibility"]+=1
                    full_check(c,r,possible,stats)
        print("completed without any order or valency bound:",d,r,dict(stats),flush=True)
```
