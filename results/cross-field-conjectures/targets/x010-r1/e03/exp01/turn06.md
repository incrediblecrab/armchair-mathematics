```python
import os
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, math, random, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def det(x,y): return x[0]*y[1]-x[1]*y[0]
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def hull(points):
    p=sorted(set(points))
    def half(seq):
        s=[]
        for x in seq:
            while len(s)>1 and det(sub(s[-1],s[-2]),sub(x,s[-1]))<=0: s.pop()
            s.append(x)
        return s[:-1]
    return half(p)+half(p[::-1])

def dictionary(V,r):
    m,n=r.numerator,r.denominator
    pts=set(V)
    # Store algebraic sites numerically only after exact discriminant decisions.
    other=[]
    for a,b in zip(V,V[1:]+V[:1]):
        u,v=a; d,e=sub(b,a)
        def insert(t):
            if 0<t<1:
                if isinstance(t,F): pts.add((u+t*d,v+t*e))
                else: other.append((float(u)+t*float(d),float(v)+t*float(e)))
        for c,h in ((u,d),(v,e),(n*e*u-m*d*v,(n-m)*d*e)):
            if h: insert(-c/h)
        for h,k in V:
            A=(m-n)*d*e
            B=(m-n)*(u*e+d*v)-m*h*e+n*k*d
            C=(m-n)*u*v-m*h*v+n*k*u
            if not A:
                if B: insert(-C/B)
                continue
            D=B*B-4*A*C
            if D<0: continue
            i,j=math.isqrt(D.numerator),math.isqrt(D.denominator)
            if i*i==D.numerator and j*j==D.denominator:
                for t in {(-B+F(i,j))/(2*A),(-B-F(i,j))/(2*A)}: insert(t)
            else:
                q=-.5*(float(B)+math.copysign(math.sqrt(float(D)),float(B)))
                insert(q/float(A)); insert(float(C)/q)
    return list(dict.fromkeys((float(x),float(y)) for x,y in sorted(pts)))+other

def unique(points,scale):
    out=[]; keys=set()
    for x in points:
        key=tuple(round(float(v)/s,11) for v,s in zip(x,scale))
        if key not in keys:
            keys.add(key); out.append(tuple(map(float,x)))
    return out

class LP:
    def __init__(self,x,r):
        n=self.n=len(x); i,j=np.triu_indices(n,1); z=np.arange(n); e=n+np.arange(len(i))
        self.q=x*x
        rows=[2*z,2*z+1,z*0+2*n];cols=[z,z,z];vals=[-x[:,0],-float(r)*x[:,1],np.ones(n)]
        for k in (0,1):
            t=x[i,k]-x[j,k]
            rows.extend([2*i+k,2*j+k]); cols.extend([e,e]); vals.extend([t,-t])
        self.M=coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),
                          shape=(2*n+1,n+len(i))).tocsc()
        self.c=np.zeros(n+len(i)); self.b=np.r_[np.zeros(2*n),1.]
    def opt(self,w):
        self.c[:self.n]=-self.q@w
        z=linprog(self.c,A_eq=self.M,b_eq=self.b,method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not z.success: raise ArithmeticError(z.message)
        return z.x[:self.n]@self.q,z

def frontier(M):
    u=np.array([1.,0.]); v=1-u
    p=M.opt(v)[0]; q=M.opt(u)[0]
    W=[(v,p),(u,q)]; todo=[(p,q)]; calls=0
    while todo:
        p,q=todo.pop(); w=np.array([p[1]-q[1],q[0]-p[0]])
        if min(w)<=1e-10: continue
        w/=sum(w); s=M.opt(w)[0]; calls+=1
        if calls>90: raise ArithmeticError("frontier recursion")
        if w@(s-(p+q)/2)>1e-9: todo.extend(((p,s),(s,q)))
        else: W.append((w,s))
    return W

def generate(rng,it):
    r=rng.choice(list(map(F,["3/2","2","5/2","3","4","5","7","10"])))
    z=F(rng.randrange(-12,13),rng.choice([3,4,5,6,8]))
    if z in (0,1) or (r-1)*z>=r: return
    x=(z,z-1)
    # K_h(u,u-1)=(r-1)(u-z)^2. The double root is physical:
    # x-h=[1-(1-1/r)z] Lambda x.
    h=((1-1/r)*z*z,(r-1)*(z-1)**2)
    a=z-F(rng.randrange(1,20),rng.choice([2,3,4,6]))
    b=z+F(rng.randrange(1,20),rng.choice([2,3,4,6]))
    L=(a,a-1); R=(b,b-1)
    V=[L,R,h]
    if it%3:
        t=F(rng.randrange(-24,25),rng.choice([2,3,4,6]))
        height=rng.choice([F(1,3),F(2,3),F(1),F(3,2),F(2),F(3)])*(h[1]-h[0]+1)
        V.append((t,t-1+height))
    V0=hull(V)
    if len(V0)!=len(V) or min(det(a,b) for a,b in zip(V0,V0[1:]+V0[:1]))<=0: return
    # Push the hub away from the left endpoint. The old polygon stays inside.
    eps=rng.choice([F(1,32),F(1,128),F(1,512)])
    H=tuple(h[k]+eps*(h[k]-L[k]) for k in (0,1))
    D=(H[1]-r*H[0]-(r-1))**2-4*(r-1)*r*H[0]
    if D>=0: return
    V1=hull([H if v==h else v for v in V0])
    if len(V1)!=len(V0): return
    return V0,V1,r,x,h,eps

t=time.monotonic(); rng=random.Random(6067943)
attempts=cases=normals=failed=0; byn={3:0,4:0}; best=None; hits=[]; influential=[]
while time.monotonic()-t<220 and not hits:
    attempts+=1; item=generate(rng,attempts)
    if not item: continue
    V0,V,r,x,h,eps=item
    scale=np.max(np.abs(np.asarray(V,dtype=float)),axis=0)
    S=unique(dictionary(V,r),scale); old=unique(dictionary(V0,r),scale)
    extra=[tuple((a[k]*(5-i)+b[k]*i)/5 for k in (0,1))
           for a,b in zip(V,V[1:]+V[:1]) for i in range(1,5)]
    extra.extend(tuple((2*a[k]+b[k])/4 for k in (0,1)) for a,b in zip(V,V[1:]+V[:1]))
    X=unique(S+[x,h]+old+extra,scale)
    try:
        M=LP(np.asarray(S)/scale,r); T=LP(np.asarray(X)/scale,r)
        W=frontier(M); cases+=1; byn[len(V)]+=1
        for w,p in W:
            q,sol=T.opt(w); gap=float(w@(q-p)); normals+=1
            if best is None or gap>best[0]:
                best=(gap,[(str(i),str(j)) for i,j in V0],str(r),tuple(map(str,x)),str(eps),
                      w.tolist(),p.tolist(),q.tolist(),len(S),len(X))
            if gap>1e-7:
                I=np.flatnonzero(sol.x[:T.n]>1e-8)
                hits.append((best,[(int(i),X[i],float(sol.x[i])) for i in I],
                             [(str(i),str(j)) for i,j in V]))
                break
        # Diagnostic: is the vanishing root indispensable at the collision?
        if cases%4==0 and not hits:
            target=np.asarray(x,dtype=float)/scale
            O=np.asarray(old)/scale; keep=np.max(abs(O-target),axis=1)>1e-9
            assert np.any(~keep)
            if np.count_nonzero(keep)>=4:
                M0=LP(O[keep],r); T0=LP(O,r)
                for w,p in frontier(M0):
                    q,_=T0.opt(w)
                    if w@(q-p)>1e-7:
                        influential.append((float(w@(q-p)),[(str(i),str(j)) for i,j in V0],
                                            str(r),tuple(map(str,x)),w.tolist()))
                        break
    except ArithmeticError: failed+=1
print("generated, screened by sides, enlargement normals, solver failures:",attempts,byn,normals,failed)
print("largest normalized support difference:",best)
print("root-removal losses at the collision:",len(influential),sorted(influential,reverse=True)[:3])
print("candidate gaps:",hits)
```
