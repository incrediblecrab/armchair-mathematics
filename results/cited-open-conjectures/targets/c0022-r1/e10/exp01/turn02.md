```python
from math import isqrt
from collections import Counter
import sympy as sp

# Independent audit: no modular sieve. Include small valencies, test both
# possible interior distances, and compute multiplicities from the cosines.
def layers(k):
    h = k//2
    for C in range(1,h+1):
        n2,r = divmod(k*(k-1),C)
        if r: continue
        for H in range(C,h+1):
            n3,r = divmod(n2*(k-C),H)
            if r: continue
            for J in range(H,h+1):
                n4,r = divmod(n3*(k-H),J)
                if r: continue
                for V in range(J,h+1):
                    n5,r = divmod(n4*(k-J),V)
                    if not r and not n5*(k-V)%h:
                        yield (0,1,C,H,J,V),(1,k,n2,n3,n4,n5)

def findroot(k,v,a,b,c):
    if k==2:
        assert ((2-a)*2+b)*2==c
        return 2
    # f(k)=k*w2*(v-k)>0, f(v)=-w3*w4*(v-k)<0.
    for l,h,up in ((0,k,1),(k,v,-1),(v,a,1)):
        while h-l>1:
            t=(l+h)//2
            y=((t-a)*t+b)*t-c
            if y==0: return t
            if y*up<0: l=t
            else: h=t
    return None

def sign(x):
    return (x>0)-(x<0)

def signs(k,C,a,c,r):
    # T is the largest squared root. Work in Q[T, sqrt(T)] exactly.
    s,p=a-r,c//r
    q=s*s-4*p
    if 2*r>=s and (2*r-s)**2>=q:
        s,p,q=2*r,r*r,0
    def st(E):
        x,y=E
        A,B=2*x+s*y,y
        if not q or not B: return sign(A)
        if A*B>=0: return sign(B)
        return sign(A)*sign(A*A-q*B*B)
    def mul(E,F):
        x,y=E
        z,w=F
        return (x*z-p*y*w,x*w+y*z+s*y*w)
    def sr(E,F):
        # sign(E+sqrt(T)*F)
        e,f=st(E),st(F)
        if not e: return f
        if not f or e==f: return e
        X,Y=mul(E,E),mul((0,1),mul(F,F))
        return e*st((X[0]-Y[0],X[1]-Y[1]))
    den=k*(k-1)*(k-C)
    g=k+(k-1)*C
    return (
        (sr((-40*den,0),(81*(k-1)*(k-C)+121*g,-121)),
         sr((18*den,0),(144*g,-144))),
        (sr((k*(142-21*k),-121),(100*(k-1),0)),
         st((k*(56*k+88),-144)))
    )

z=sp.symbols('z')
def poly(x):
    return sp.Poly(x,z,domain=sp.QQ)
Z,one=poly(z),poly(1)
def multiplicities(k,cs,ns,a,b,c):
    # u_i(theta) = theta^(i mod 2) * U_i(theta^2).
    U=[one,poly(sp.Rational(1,k))]
    for i in range(1,5):
        U.append(((Z if i%2 else one)*U[i]-cs[i]*U[i-1])
                 .mul_ground(sp.Rational(1,k-cs[i])))
    norm=sum((ns[i]*(Z if i%2 else one)*U[i]**2 for i in range(6)),poly(0))
    N=sum(ns[1::2])
    # By antisymmetry the full norm is 2*norm, and |X|=4*N.
    out=[]
    for fac,e in poly(z**3-a*z**2+b*z-c).factor_list()[1]:
        assert e==1
        m=sp.invert(norm,fac).mul_ground(2*N).rem(fac)
        ok=m.degree()==0 and m.LC().is_Integer and m.LC()>0
        out.append((fac.as_expr(),m.as_expr(),bool(ok),fac.degree()))
    return out

counts=Counter()
patterns=Counter()
failures=Counter()
targets=[]
for k in range(2,297,2):
    group="2..32" if k<=32 else "34..296"
    for cs,ns in layers(k):
        counts[group,"integral layers"]+=1
        C,H,J,V=cs[2:]
        w2,w3,w4,w5=(k-1)*C,(k-C)*H,(k-H)*J,(k-J)*V
        v=w4+w5
        a=k+w2+w3+v
        b=k*(w3+v)+w2*v+w3*w5
        c=k*w3*w5
        r=findroot(k,v,a,b,c)
        if r is None: continue
        counts[group,"integer root"]+=1
        ss=signs(k,C,a,c,r)
        for i,pair in zip((9,10),ss):
            patterns[group,i,pair]+=1
        if (1,1) not in ss: continue
        ms=multiplicities(k,cs,ns,a,b,c)
        failed=tuple(sorted(deg for _,_,ok,deg in ms if not ok))
        failures[group,failed]+=1
        if not failed: targets.append((k,cs[2:],ss))
        if (k,cs[2:])==(50,(2,2,2,4)):
            print("worked example: layers 0..5",ns,"|X|",4*sum(ns[1::2]),
                  "signs at 9 and 10",ss,"multiplicity residues",ms,flush=True)
print("counts",sorted(counts.items()))
print("sign pairs",sorted(patterns.items()))
print("degrees of factors failing the cosine-norm multiplicity test",sorted(failures.items()))
print("surviving formal winners",targets)
```
