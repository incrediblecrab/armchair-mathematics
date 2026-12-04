```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
import itertools, math
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.linalg import qr

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def at(a,d,t): return tuple(x+t*y for x,y in zip(a,d))
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def pars(a,b): return [(a,sub(b,a))]
def sides(V): return [(a,sub(b,a)) for a,b in zip(V,V[1:]+V[:1])]
def xy(a): return tuple(map(F,a))
def dictionary(V,r):
    S=set(V)
    def load(x): return (x[0],r*x[1])
    for a,d in sides(V):
        def add(t):
            if 0<t<1: S.add(at(a,d,t))
        for c,h in ((a[0],d[0]),(a[1],d[1]),(det(d,load(a)),det(d,load(d)))):
            if h: add(-c/h)
        for h in V:
            A=det(d,load(d)); B=det(d,load(a))+det(sub(a,h),load(d)); C=det(sub(a,h),load(a))
            if A==0:
                if B: add(-C/B)
                continue
            D=B*B-4*A*C
            if D<0: continue
            i,j=math.isqrt(D.numerator),math.isqrt(D.denominator)
            if i*i==D.numerator and j*j==D.denominator:
                add((-B+F(i,j))/(2*A)); add((-B-F(i,j))/(2*A))
            else:
                vals=[C,A+B+C]; t=-B/(2*A)
                if 0<t<1: vals.append((A*t+B)*t+C)
                assert not min(vals)<0<max(vals), "unexpected irrational dictionary point"
    return sorted(S)

def dictionary_frontier(S,r):
    n=len(S); pairs=list(itertools.combinations(range(n),2))
    M=sp.zeros(2*n+1,n+len(pairs)); b=sp.zeros(2*n+1,1); b[-1]=1
    for i,(u,v) in enumerate(S): M[2*i,i]=-u; M[2*i+1,i]=-r*v; M[2*n,i]=1
    for e,(i,j) in enumerate(pairs,n):
        for k,t in enumerate(sub(S[i],S[j])): M[2*i+k,e]=t; M[2*j+k,e]=-t
    N=np.array(M,float); bb=np.array(b,float).ravel()
    Q=[(u*u,v*v) for u,v in S]
    designs={}
    def opt(w):
        c=np.r_[[float(-dot(w,q)) for q in Q],np.zeros(len(pairs))]
        z=linprog(c,A_eq=N,b_eq=bb,method="highs-ds")
        assert z.success
        I=np.flatnonzero(z.x>1e-9).tolist()
        s,par=M[:,I].gauss_jordan_solve(b)
        assert not par.rows and min(s)>=0 and M[:,I]*s==b
        vs=dict(zip(I,map(F,s)))
        q=tuple(sum(vs.get(i,0)*v[k] for i,v in enumerate(Q)) for k in (0,1))
        designs[q]=([(i,str(v)) for i,v in vs.items() if i<n],
                    [(pairs[i-n],str(v)) for i,v in vs.items() if i>=n])
        return q
    v=xy((0,1)); u=xy((1,0)); p=opt(v); q=opt(u)
    bounds={v:p[1],u:q[0]}; todo=[(p,q)]
    while todo:
        p,q=todo.pop(); v=(p[1]-q[1],q[0]-p[0])
        if min(v)<=0: continue
        w=tuple(z/sum(v) for z in v); s=opt(w)
        if dot(w,s)>dot(w,p): todo.extend(((p,s),(s,q)))
        else:
            assert dot(w,s)==dot(w,p)
            bounds[w]=dot(w,p)
    return bounds,designs

# Test the whole polygon, not just another grid: U is a rigid field plus
# positive boundary hinges. The three unrestricted coefficients give u,v,uv
# in Lambda x . U. On each cell all that remains is a quadratic.
def certify(V,S,r,w,C):
    ed=sides(V)
    def K(h,x): return det(sub(x,h),(x[0],r*x[1]))
    q=lambda x: w[0]*x[0]**2+w[1]*x[1]**2
    src=set(S)
    for a,d in ed:
        for i in range(1,8): src.add(at(a,d,F(i,8)))
    hinges=[(h,sub(t,h)) for h in V for t in sorted(src)
            if all(not(det(s,sub(h,a))==0 and det(s,sub(t,a))==0) for a,s in ed)]
    # At a sample on an active cut, the larger trace gives a linear inequality
    # because all hinge coefficients are nonnegative.
    def row(x,probe=None):
        u,v=x; y=probe if probe is not None else x
        out=[u,v,u*v]
        for h,d in hinges:
            a=det(d,sub(y,h)); k=K(h,x)
            out.append(k if a>0 else 0 if a<0 else max(k,0))
        return out
    eq=[]
    def point(x):
        eq.append((row(x),C-q(x)))
    def bern(a,b):
        m=at(a,sub(b,a),F(1,2))
        A=row(a,m); B=row(b,m); M=row(m,m)
        eq.append(([2*z-(x+y)*F(1,2) for x,y,z in zip(A,B,M)],
                   C-(2*q(m)-(q(a)+q(b))/2)))
    for a,d in ed:
        k=int(d[0]==0)
        ts=sorted(set((x[k]-a[k])/d[k] for x in src if det(sub(x,a),d)==0))
        for t in ts: point(at(a,d,t))
        for t,s in zip(ts,ts[1:]):
            # Enclosing Bernstein control values, not just midpoint samples.
            m=(s+t)/2; bern(at(a,d,t),at(a,d,m)); bern(at(a,d,m),at(a,d,s))
    center=tuple(sum(x[k] for x in V)/len(V) for k in (0,1))
    point(center)
    for x in S: point(at(center,sub(x,center),F(2,3)))
    for iteration in range(12):
        A=np.array([v for v,b in eq],float); B=np.array([b for v,b in eq],float)
        c=[0]*3+[1.]*len(hinges)
        z=linprog(c,A_ub=A,b_ub=B,bounds=[(None,None)]*3+[(0,None)]*len(hinges),
                  method="highs-ds",options={"dual_feasibility_tolerance":1e-9,
                                              "primal_feasibility_tolerance":1e-9})
        if not z.success: return ("no field in this ansatz",iteration,z.status)
        ids=[j for j in range(len(c)) if abs(z.x[j])>1e-8]
        y=[F(float(z.x[j])).limit_denominator(10**7) for j in ids]
        def good(y):
            return all(v>=0 for j,v in zip(ids,y) if j>=3) and all(
                sum(row[j]*v for j,v in zip(ids,y))<=rhs for row,rhs in eq)
        if not good(y):
            tight=np.flatnonzero(abs(B-A@z.x)<2e-8)
            T=A[tight][:,ids]
            _,R,perm=qr(T.T,pivoting=True,mode="economic")
            if len(perm)<len(ids) or min(abs(np.diag(R)))<1e-9: return ("rank failure",iteration)
            chosen=tight[perm[:len(ids)]]
            H=sp.Matrix([[eq[i][0][j] for j in ids] for i in chosen])
            y=list(map(F,H.inv()*sp.Matrix([eq[i][1] for i in chosen])))
            if not good(y): return ("exact reconstruction failed",iteration)
        coeff=dict(zip(ids,y))
        active=[(hinges[j-3],coeff[j]) for j in ids if j>=3 and coeff[j]]
        segments=ed+[h for h,v in active]
        worst=F(0); witness=None; count=0
        for a,d in segments:
            ts={F(0),F(1)}
            for (h,e),v in active:
                D=det(d,e)
                if D:
                    t=det(sub(h,a),e)/D
                    if 0<t<1: ts.add(t)
            T=sorted(ts)
            for t,s in zip(T,T[1:]):
                x=at(a,d,(t+s)/2)
                fixed=[]; on=[]
                for (h,e),b in active:
                    sig=det(e,sub(x,h))
                    if sig>0: fixed.append((h,b))
                    if sig==0: on.append((h,b))
                for bits in itertools.product((0,1),repeat=len(on)):
                    hs=fixed+[pair for pair,i in zip(on,bits) if i]
                    def val(T):
                        x=at(a,d,T); u,v=x
                        return q(x)+coeff.get(0,0)*u+coeff.get(1,0)*v+coeff.get(2,0)*u*v+sum(
                            b*K(h,x) for h,b in hs)-C
                    f,g,m=val(t),val(s),val((t+s)/2)
                    # In local coordinates lambda in [0,1], f + L*lambda + D*lambda^2.
                    D=2*(f+g-2*m); L=g-f-D
                    candidates=[(f,t),(g,s)]
                    if D<0 and 0<(l:=-L/(2*D))<1: candidates.append((f+L*l+D*l*l,t+l*(s-t)))
                    count+=1
                    for v,tt in candidates:
                        if v>worst: worst=v; witness=at(a,d,tt)
        if worst==0:
            return ("GLOBAL",count,tuple(str(coeff.get(i,0)) for i in range(3)),
                    [(tuple(map(str,h)),tuple(map(str,at(h,d,F(1)))),str(b)) for (h,d),b in active])
        point(witness)
    return ("iteration limit",float(worst))

for coords,r in [([(-3,-6),(4,-6),(0,6)],F(5,2)),
                 ([(-9,7),(-6,0),(0,-3),(6,7)],F(8))]:
    V=list(map(xy,coords)); S=dictionary(V,r); bounds,designs=dictionary_frontier(S,r)
    print("P",coords,"rho",str(r),"sorted S:",[tuple(map(str,x)) for x in S],flush=True)
    for p,D in designs.items(): print("feasible moments",tuple(map(str,p)),"mass,edges",D)
    for w,C in bounds.items():
        cert=certify(V,S,r,w,C)
        print("normal",tuple(map(str,w)),"C",str(C),"certificate",cert,flush=True)
```
