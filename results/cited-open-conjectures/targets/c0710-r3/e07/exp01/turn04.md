```python
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from sympy import factorint

rows = [
    ((0,2,9,10,27,34),F(18),F(-12),-1,-2500,F(-50),F(2450)),
    ((0,3,5,27,30,35),F(-45),F(-60),-4,-9,F(6),F(30)),
    ((0,10,15,18,25,42),F(150,7),F(-60,7),-1,-36,F(-6),F(30)),
    ((0,16,17,18,25,50),F(50,3),F(-10,3),17,81,F(9),F(-72)),
    ((0,18,25,26,27,50),F(450,17),F(-60,17),-1,-4,F(-2),F(2))]
def square(n):
    return n>=0 and isqrt(n)**2==n
def fsqrt(z):
    if z<0 or not square(z.numerator) or not square(z.denominator): return None
    return F(isqrt(z.numerator),isqrt(z.denominator))
def primef(n):
    return sorted(map(int,factorint(abs(n))))
def descent(a,b):
    ps=primef(b)
    ds=sorted({sg*prod(p for p,flag in zip(ps,flags) if flag)
               for sg in (-1,1) for flags in product(range(2),repeat=len(ps))})
    yes=[]; no={}
    for d in ds:
        f=b//d
        if d<0 and f<0 and (a<=0 or a*a<4*b):
            no[d]="real"
            continue
        for p in primef(2*b*(a*a-4*b)):
            # An integral primitive pair has a unit coordinate locally;
            # homogeneity permits scaling that coordinate to 1.
            for k in range(1,9 if p==2 else 4):
                m=p**k
                if m>100000: break
                qr={i*i%m for i in range(m)}
                if not any((d*t**4+a*t*t+f)%m in qr for t in range(m)) and not any(
                        (d+a*t*t+f*t**4)%m in qr for t in range(0,m,p)):
                    no[d]=m
                    break
            if d in no: break
        if d not in no: yes.append(d)
    return yes,no

def add(P,Q,B,C):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x==w and y==-v: return None
    m=(3*x*x-2*(B+C)*x+B*C)/(2*y) if x==w else (v-y)/(w-x)
    xx=m*m+B+C-x-w
    return xx,m*(x-xx)-y

for s,h,e,B,C,X,Y in rows:
    best=None
    for r in (0,B,C):
        j,k=[i for i in (0,B,C) if i!=r]
        a,b=2*r-j-k,(r-j)*(r-k)
        L,Lno=descent(a,b)
        M,Mno=descent(-2*a,a*a-4*b)
        rec=(len(L)*len(M),len(Lno)+len(Mno),r,a,b,L,M,Lno,Mno)
        if best is None or rec[:2]<best[:2]: best=rec
    bound,_,r,a,b,L,M,Lno,Mno=best
    print("\nseed",s,"isogeny at",r,"(a,b)",(a,b),"classes",L,M,
          "bound on 4*2^rank",bound)
    if bound!=4: continue
    print("omitted class -> obstructing modulus (or real):",Lno,Mno)
    T2=[None]+[(F(x),F(0)) for x in (0,B,C)]
    tors=T2+[add((X,Y),P,B,C) for P in T2]
    assert len(set(tors))==8
    rr=sorted({((i-h-e)/(i-h+e))**2 for i in s})
    # X is the coordinate at z=1, so X(z)=X*(z-rr[0])/(1-rr[0]).
    finite=set()
    lifts=[]
    for xx in sorted({P[0] for P in tors if P is not None}):
        z=rr[0]+xx*(1-rr[0])/X
        u=fsqrt(z); ts=[]
        if u is not None:
            for v in sorted({u,-u}):
                if v==1: ts.append("infinity")
                else:
                    t=h+e*(1+v)/(1-v)
                    ts.append(str(t))
                    finite.add(t)
        lifts.append((str(xx),str(z),ts))
    finite.add(h-e) # pole of u, maps to O if it is realized
    print("all finite torsion x, z, lifted t:",lifts,"exceptional t:",h-e)
    admiss=[]
    for t in sorted(finite):
        n,k=t.numerator,t.denominator
        c=next(k*i-n for i in s if k*i!=n)
        q,A=k*c,-n*c
        if not all(square(A+q*i) for i in s): continue
        for left in range(s[-1]-56,1):
            hits=tuple(i for i in range(57) if square(A+q*(i+left)))
            admiss.append((str(t),q,A+left*q,hits))
    print("admissible containing windows (t,q,a,indices):",admiss)
```
