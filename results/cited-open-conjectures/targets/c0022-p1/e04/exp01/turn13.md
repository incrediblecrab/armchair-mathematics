```python
from math import isqrt
from collections import Counter
import sympy as S

# Complete the previously unbounded-order d=12 bipartite cover case.
# First use the folded graph. It has diameter 6, is bipartite, and its
# eigenvalues are 0, +/-k, +/-sqrt(y), +/-sqrt(z). Its second and fourth
# moments cheaply impose integrality of all these multiplicities.
x = S.symbols("x")
def P(f): return S.Poly(f,x,domain=S.QQ)
X,one = P(x),P(1)
def uniformly_beats(k,r,j):
    U=((k*X**2-1).mul_ground(S.Rational(1,k-1)) if j==2 else
       X**3*S.Rational(1,2)-X*S.Rational(1,k-1))
    g=121*(r-1+U)-(12-j)**2*(r-1+X)
    return g.eval(0)>0 and g.eval(1)>0 and g.count_roots(0,1)==0
bounds={2:{2:298,3:22},3:{2:6}}
for r,J in bounds.items():
    assert set(J)=={j for j in range(2,6) if r*(12-j)**2>(r-1)*144}
    assert all(uniformly_beats(K,r,j) for j,K in J.items())

def generate(k,r):
    m=k//r
    def rec(c,sizes,fac):
        h=len(c)
        choices=(m,) if h==6 else range(c[-1],m+1)
        for z in choices:
            mult=sizes[-1]*(k-c[-1])
            size,rem=divmod(mult,z)
            if rem or (h==6 and size%r): continue
            f=fac[-1]*z
            if any(f%(fac[i]*fac[h-i]) for i in range(1,h//2+1)): continue
            if h>=3:
                mu=c[2]
                u,v=c[-2:]
                # Three entries of the shell quotient of (A^2-kI)/c2.
                if (v*z)%mu or ((k-v)*(k-z))%mu or ((k-v)*z+v*(k-u)-k)%mu:
                    continue
            C=c+(z,)
            # The outermost diagonal of the shell quotient of A_j equals
            # b_i...b_{i+j-1}/(c_1...c_j). Use every new full product.
            Bprod=1
            ok=True
            cf=fac+(f,)
            for j in range(1,min(h,6)+1):
                Bprod*=k-C[h+1-j]
                if Bprod%cf[j]:
                    ok=False
                    break
            if not ok: continue
            if h<6:
                yield from rec(C,sizes+(size,),cf)
            else:
                N=sum(sizes)+size//r
                yield C,N
    yield from rec((0,1),(1,k),(1,1))

def folded_spectrum(k,C,N):
    # Square edge weights of the symmetrized folded shell tridiagonal.
    # Last backward count of the folded graph is k, not k/r.
    w=[(k-C[i])*(C[i+1] if i<5 else k) for i in range(6)]
    tr=sum(w)
    e2=sum(w[i]*w[j] for i in range(6) for j in range(i+2,6))
    Y=tr-k*k                       # y+z
    Z=e2-k*k*Y                     # yz (disjoint 2-edge matchings)
    D=Y*Y-4*Z
    assert Y>0 and Z>0 and D>0
    assert N%2==0
    T1=N*k//2-k*k
    T2=(N//2)*(k*k+k*(k-1)*C[2])-k**4
    a=isqrt(D)
    if a*a!=D:
        # Conjugacy forces equal multiplicities.
        if T2*Y!=T1*(Y*Y-2*Z): return False
        m,rem=divmod(T1,Y)
        return not rem and m>0 and 2+4*m<N
    assert (Y+a)%2==0
    y,z=(Y+a)//2,(Y-a)//2
    my,ry=divmod(T2-z*T1,y*(y-z))
    mz,rz=divmod(y*T1-T2,z*(y-z))
    return not ry and not rz and min(my,mz)>0 and 2+2*(my+mz)<N

def full_spectrum(k,C,r,N):
    # Symmetric component = folded eigenvalues. On the fibre-sum-zero
    # component the boundary u6=0 gives the leading 6-by-6 quotient. Use
    # the full shell characteristic polynomial for the final certificate.
    c=C+tuple(k-a for a in C[-2::-1])
    b=tuple(k-a for a in c)
    def continuant(start):
        p,q=P(0),one
        for i in range(start,13):
            p,q=q,X*q-(b[i-1]*c[i] if i>start else 0)*p
        return q
    char=continuant(0)
    tail=N*r*continuant(1)
    der=char.diff()
    fac=char.factor_list()[1]
    total=0
    for f,m in fac:
        assert m==1
        g,v=tail.rem(f),der.rem(f)
        mult=g.LC()/v.LC()
        if not mult.is_Integer or mult<=0 or g!=mult*v: return None
        total+=int(mult)*f.degree()
    assert total==N*r
    return b,c,char,fac

def signs(k,r,b,c,char,fac):
    roots=char.intervals(eps=S.Rational(1,10**10))
    assert len(roots)==13 and roots[-1]==((k,k),1)
    (lo,hi),_=roots[-2]
    h=X-lo if lo==hi else next(f for f,_ in fac if f.count_roots(lo,hi))
    u=[one,X.mul_ground(S.Rational(1,k)).rem(h)]
    for i in range(1,12):
        u.append(((X*u[i]-c[i]*u[i-1]).mul_ground(S.Rational(1,b[i]))).rem(h))
    assert all(((r-1)*u[12-i]+u[i]).rem(h).is_zero for i in range(6))
    assert (X*u[-1]-k*u[-2]).rem(h).is_zero
    def sign(v):
        nonlocal lo,hi
        v=v.rem(h)
        if v.is_zero: return 0
        while True:
            l=t=S.Integer(0)
            for coeff in v.all_coeffs():
                corners=l*lo,l*hi,t*lo,t*hi
                l,t=min(corners)+coeff,max(corners)+coeff
            if l>0: return 1
            if t<0: return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    return {i:tuple(sign(i*i*(one-u[e])-e*e*(one-u[i])) for e in (11,12))
            for i in range(7,11)}

for r,J in bounds.items():
    stats=Counter()
    for k in range(3,max(J.values())):
        if k%r: continue
        for C,N in generate(k,r):
            stats["partial intersection divisibilities"]+=1
            if not folded_spectrum(k,C,N): continue
            stats["folded multiplicities"]+=1
            spec=full_spectrum(k,C,r,N)
            if spec is None: continue
            stats["full multiplicities"]+=1
            sg=signs(k,r,*spec)
            print("full survivor: d,r,k,n",12,r,k,N*r,
                  "first-half c",C,"signs vs endpoints",sg,flush=True)
            if (1,1) in sg.values(): stats["strict array reversals"]+=1
        if k%50==0: print("finished r,k",r,k,dict(stats),flush=True)
    print("uncapped d=12 completed, r =",r,dict(stats),flush=True)
```
