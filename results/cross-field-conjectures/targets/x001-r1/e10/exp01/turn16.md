```python
import itertools, math, time
from fractions import Fraction as F
import numpy as np
import sympy as sp

# Can the actual Frobenius norm rescue the strongest non-elementary cut
# even though its projection fails? Test ALL real independent CHSH lifts
# of that cut, for the entire anisotropy interval, at the same three frames.
D = np.array([[0,0,0,2,0,-2],[0,0,0,0,-2,-2],[2,0,-1,-1,0,2],
              [2,-2,-1,0,2,-1],[0,0,1,1,-1,-1],[0,2,1,-2,-1,0]],int)
fs = [(143,24),(55,48),(5,12)]
Q = np.kron(np.eye(3,dtype=int),[[1,1],[1,-1]])
S = 1-2*((np.arange(32)[:,None]>>np.arange(6))&1)
V = 1-2*((np.arange(64)[:,None]>>np.arange(6))&1)
vD = S@D@V.T
qs = np.stack([S[:,2*i:2*i+2]@np.array([[1,1],[1,-1]])@V[:,2*i:2*i+2].T
               for i in range(3)],axis=-1)
ineq = []
for p in itertools.product((-2,2),repeat=3):
    gamma = int(vD[np.all(qs==p,axis=-1)].max())
    ineq.append(((gamma,*p),1))
ineq.append(((-1,0,0,0),0))
W = {}
for rows in itertools.combinations(ineq,4):
    X = sp.Matrix([r[0] for r in rows])
    if not X.det():
        continue
    v = tuple(F(int(a.p),int(a.q)) for a in X.inv()*sp.Matrix([r[1] for r in rows]))
    if all(sum(x*y for x,y in zip(r,v))<=b for r,b in ineq):
        W[(v[0],sum(v[1:]))] = v
# A lift M=lambda D+sum_i k_i Q_i contributes only
# lambda H_D+2(sum_i k_i)W, since H_{Q_i}=2W. Negation permits lambda>=0.
def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def chain(pts):
    a=[]
    for p in pts:
        while len(a)>1 and cross(a[-2],a[-1],p)<=0:
            a.pop()
        a.append(p)
    return a[:-1]
pts=sorted(W)
hull=chain(pts)+chain(pts[::-1])
print("conditional maxima of D in lexicographic CHSH-sign order",
      [u[0][0] for u in ineq[:-1]],flush=True)
print("exact projected classical unit ball, lambda>=0, (lambda,sum k_i)",
      [(str(a),str(b)) for a,b in hull],flush=True)

T=1<<96
zero=(F(0),F(0))
def sqrtbox(x):
    n,d=x.numerator,x.denominator
    a,b=math.isqrt(n),math.isqrt(d)
    if a*a==n and b*b==d:
        return F(a,b),F(a,b)
    a=math.isqrt(T*T*n//d)
    return F(a,T),F(a+1,T)
def add(a,b):
    return a[0]+b[0],a[1]+b[1]
def neg(a):
    return -a[1],-a[0]
def sc(c,a):
    return (c*a[0],c*a[1]) if c>=0 else (c*a[1],c*a[0])
def mul(a,b):
    v=[x*y for x in a for y in b]
    return min(v),max(v)
def sq(a):
    return (0 if a[0]<=0<=a[1] else min(x*x for x in a),max(x*x for x in a))

vs = [w for i,j in fs for w in ((i,j),(-j,i))]
co={}
for s,(i,j) in enumerate(fs):
    for r,sg in enumerate((1,-1)):
        for v,b in enumerate(vs):
            for u,sign in ((2*s,1),(2*s+1,sg)):
                for l,m in itertools.product(range(2),repeat=2):
                    key=(u,v)
                    if key not in co:
                        co[key]=[F(0)]*4
                    co[key][2*l+m]+=F(int(D[2*s+r,v])*sign*vs[u][l]*b[m],i*i+j*j)
def ranges(l,r):
    # H_D = R(z) diag(1,sqrt(z))/sqrt(1+z); each entry of R is
    # a rational linear combination of sqrt((a+b*z)/(c+d*z)).
    rr,der=[zero]*4,[zero]*4
    for (u,v),vals in co.items():
        if not any(vals):
            continue
        a,b=(j*j for j in vs[u])
        c,d=(j*j for j in vs[v])
        L,U=(a+l*b)/(c+l*d),(a+r*b)/(c+r*d)
        f=sqrtbox(min(L,U))[0],sqrtbox(max(L,U))[1]
        g=sc(F(b*c-a*d,2),(1/((a+r*b)*(c+r*d)),1/((a+l*b)*(c+l*d))))
        df=mul(f,g)
        for j,t in enumerate(vals):
            rr[j]=add(rr[j],sc(t,f))
            der[j]=add(der[j],sc(t,df))
    return rr,der

def deficit(l,r,rs,lam,K):
    a,b=rs
    a=[add(sc(lam,h),(2*K,2*K) if j in (0,3) else zero) for j,h in enumerate(a)]
    b=[sc(lam,h) for h in b]
    x,y=add(sq(a[0]),sq(a[2])),add(sq(a[1]),sq(a[3]))
    dx=sc(2,add(mul(a[0],b[0]),mul(a[2],b[2])))
    dy=sc(2,add(mul(a[1],b[1]),mul(a[3],b[3])))
    f=add((1+l,1+r),neg(add(x,mul((l,r),y))))
    df=add((1,1),neg(add(dx,add(y,mul((l,r),dy)))))
    return f,df

active=[p for p in hull if p[0]!=0]
origin={p:deficit(F(0),F(0),ranges(F(0),F(0)),*p)[0] for p in active}
assert all(a==b and a>=0 for a,b in origin.values())
todo=[(F(0),F(1),active)]
leaves=splits=0
start=time.monotonic()
while todo and time.monotonic()-start<245:
    l,r,pp=todo.pop()
    rs=ranges(l,r)
    rest=[]
    for p in pp:
        f,df=deficit(l,r,rs,*p)
        if f[0]>=0 or (l==0 and origin[p][0]>=0 and df[0]>=0):
            continue
        if f[1]<0:
            z=(l+r)/2
            v=W[p]
            mm=np.array([[v[0]*int(D[i,j])+(v[1+i//2]*int(Q[i,j]) if i//2==j//2 else 0)
                          for j in range(6)] for i in range(6)],dtype=object)
            beta=max(sum(abs(a) for a in row) for row in S.astype(object)@mm)
            f0,_=deficit(z,z,ranges(z,z),*p)
            assert beta==1 and f0[1]<0
            print("EXACT VIOLATION",fs,"z",z,"M",[[str(x) for x in row] for row in mm],
                  "beta",beta,"squared norm exactly 1-deficit/(1+z); excess >=",
                  -f0[1]/(1+z),flush=True)
            raise SystemExit
        rest.append(p)
    if not rest:
        leaves+=1
    else:
        if r-l<F(1,1<<48):
            print("unresolved cell",l,r,rest,flush=True)
            break
        m=(l+r)/2
        todo.extend(((m,r,rest),(l,m,rest)))
        splits+=1
else:
    if not todo:
        print("EXACT EXCLUSION: all real lifts and all z=(b/a)^2 in [0,1];",
              "cells",leaves,"bisections",splits,flush=True)
if todo:
    print("remaining cells",len(todo),flush=True)

z=F(49,64)
beta=max(abs(S@(D+2*Q)).sum(axis=1))
f,_=deficit(z,z,ranges(z,z),F(1,int(beta)),F(6,int(beta)))
lo,hi=beta**2*(1-f[1]/(1+z)),beta**2*(1-f[0]/(1+z))
print("original exemplar D+2Q, beta",beta,"squared Frobenius enclosure x 1e12",
      math.floor(lo*10**12),math.ceil(hi*10**12),flush=True)
```
