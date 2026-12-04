```python
from math import gcd, comb, isqrt
from functools import reduce
from itertools import product
from fractions import Fraction
import numpy as np

# Coordinates here are (a,b,c,E,u,v,S,T), where E=n*e, S=n*s, T=n*t.
# Eliminate the two witness variables analytically. For the empty
# flag, 2y+2z=a, 2y>=max(b,2E-a), 2z>=max(2v,2nc/(n+1),2E-a).
# For a point of type 1 take y=z=E/2; for type 3 take y=E/2 and
# z=max(c,E/2). These minimize all the required upper bounds.
def rows(n):
    a,b,c,E,u,v,S,T=np.eye(8,dtype=np.int64)
    R=[u,v,S,T,b-u-S,b-v-S,n*(c-v)-T,c-T,E-2*S,E-S-T,
       a-3*b+2*u,a-2*b-n*(c-v)+v,a-b-2*E+2*S,
       n*(a-2*c-2*E+2*T)+T,b-2*u,b-u-v,
       a-2*b,a-b-E,2*(a-u)-3*E,2*(a-v)-3*E,a-v-E-c,
       2*(a-b-c)-E,2*n*(a-c-E)-(n-1)*E,n*(a-c-E)-(n-1)*c]
    for Y in [b,2*E-a]:
        R.extend([a-Y-2*v,(n+1)*(a-Y)-2*n*c,2*a-Y-2*E])
    return [tuple(map(int,r)) for r in R]

def dot(r,p): return sum(x*y for x,y in zip(r,p))
def prim(p):
    g=reduce(gcd,p,0)
    return tuple(i//g for i in p)

def verts(n):
    V=[(1,)+(0,)*7]+[(1,)+tuple(7*int(j==i) for j in range(7)) for i in range(7)]
    ac=[127]+[(127^(1<<j))|128 for j in range(7)]
    for bit,r in enumerate(rows(n),8):
        ds=[dot(r,p) for p in V]
        if min(ds)>=0: continue
        pos=[i for i,d in enumerate(ds) if d>0]
        neg=[i for i,d in enumerate(ds) if d<0]
        keep=[i for i,d in enumerate(ds) if d>=0]
        W=[V[i] for i in keep]
        wc=[ac[i]|((1<<bit) if ds[i]==0 else 0) for i in keep]
        faces={}
        for i,k in enumerate(ac):
            while k:
                f=k&-k; faces[f]=faces.get(f,0)|(1<<i); k-=f
        for i,j in product(pos,neg):
            k=ac[i]&ac[j]
            if k.bit_count()<6: continue
            ij=(1<<i)|(1<<j); test=(1<<len(V))-1
            while k and test!=ij:
                f=k&-k; test &= faces[f]; k-=f
            if test==ij:
                W.append(prim(tuple(ds[i]*q-ds[j]*p for p,q in zip(V[i],V[j]))))
                wc.append((ac[i]&ac[j])|(1<<bit))
        V,ac=W,wc
    assert len(set(V))==len(V)
    return V

def ng(n,p):  # n times the volume in scaled coordinates
    a,b,c,E,u,v,S,T=p
    return n*(a**3-5*b**3-2*n*c**3-4*E**3+
        2*u*u*(3*(3*b-a)-4*u)+2*v*v*(3*(2*b+n*c-a)-2*(n+1)*v)+
        5*S*S*(3*(b+2*E-a)-4*S))+T*T*(3*n*(2*c+2*E-a)-(4*n+2)*T)

# Parametrize every vertex by maximal minors of seven tight rows.
def det(mat):
    A=[list(r) for r in mat]; sign=last=1
    for j in range(len(A)-1):
        if not A[j][j]:
            k=next((k for k in range(j+1,len(A)) if A[k][j]),None)
            if k is None: return 0
            A[k],A[j]=A[j],A[k]; sign=-sign
        pivot=A[j][j]
        for k in range(j+1,len(A)):
            c=A[k][j]
            for i in range(j+1,len(A)):
                A[k][i]=(A[k][i]*pivot-c*A[j][i])//last
        last=pivot
    return sign*A[-1][-1]

def basis(rr):
    piv={}; out=[]; prime=1000003
    for i,r in rr:
        v=[x%prime for x in r[1:]]
        for k in sorted(piv):
            m=v[k]; v=[(a-m*b)%prime for a,b in zip(v,piv[k])]
        k=next((j for j,x in enumerate(v) if x),None)
        if k is None: continue
        m=pow(v[k],-1,prime); piv[k]=[m*x%prime for x in v]; out.append(i)
        if len(out)==7: return out
    raise AssertionError("no independent active basis")

def dif(vals):
    v=list(vals); out=[]
    while v:
        out.append(v[0]); v=[y-x for x,y in zip(v,v[1:])]
    return out

R=[rows(n) for n in range(160)]
base=10
V=verts(base)
assert len(V)==184
poly=[]
for p in V:
    ds=[dot(r,p) for r in R[base]]
    I=basis((i,r) for i,r in enumerate(R[base]) if ds[i]==0)
    d=sum(R[0][i]!=R[1][i] for i in I)  # all rows affine in n
    pts=[]
    for n in range(d+1):
        mat=[R[n][i] for i in I]
        pts.append([(-1)**j*det([r[:j]+r[j+1:] for r in mat]) for j in range(8)])
    coef=[dif(seq) for seq in zip(*pts)]
    def val(n):
        return tuple(sum(comb(n,k)*x for k,x in enumerate(col)) for col in coef)
    q=val(base); sign=1 if q[0]>0 else -1
    assert prim(tuple(sign*x for x in q))==p
    poly.append((d,[[sign*x for x in col] for col in coef],ds))

def star(n): return (4*n-1,2*n-1,n,2*n,n-1,n-1,n,n)

def certify(start):
    for d,coef,ds in poly:
        # Comparison with the proposed minimizer has degree <=3d+5.
        ns=range(start,start+3*d+6)
        P=[tuple(sum(comb(n,k)*x for k,x in enumerate(col)) for col in coef) for n in ns]
        if not (P[0][0]>0 and min(dif(p[0] for p in P[:d+1]))>=0): return False
        for i,old in enumerate(ds):
            D=dif(dot(R[n][i],p) for n,p in zip(ns[:d+2],P))
            if old==0:
                if any(D): return False
            elif D[0]<=0 or min(D)<0: return False
        diff=dif(ng(n,p)*star(n)[0]**3-ng(n,star(n))*p[0]**3 for n,p in zip(ns,P))
        if min(diff)<0: return False
    return True

# Strictly positive initial value and nonnegative forward differences
# certify strict positivity at every subsequent INTEGER n. Preserving
# all vertex/cut zero incidences certifies completeness: old faces embed
# as faces of the new hull via their tight cuts; maximal chains preserve
# dimensions. Induct on face dimension: old facets account for every
# ridge-neighbor of each old facet, and the facet adjacency graph is
# connected. Thus all hull facets are supported by the specified cuts.
start=next((k for k in (4,5,6,8,10,16,24,40,64) if certify(k)),None)
print("parametric incidence and minimum certificate starts at",start,flush=True)
finite=range(3,start) if start is not None else (3,4,5,6,8,10,12,20,60,100)
for n in finite:
    W=verts(n)
    v=min(Fraction(ng(n,p),n*p[0]**3) for p in W)
    assert v==Fraction(ng(n,star(n)),n*star(n)[0]**3) and v>=Fraction(1,16)
    print("individual n, vertices, minimum",n,len(W),v,flush=True)
# ng(n,star) has degree <=5.
print("forward differences at 3 of 16*n*vol(star)-n*a_star^3:",
      dif(16*ng(n,star(n))-n*star(n)[0]**3 for n in range(3,9)),flush=True)
assert min(dif(16*ng(n,star(n))-n*star(n)[0]**3 for n in range(3,9)))>=0

# Finish the finite-height gap. On each plane h^2 >= sum_{L in H} w_L^2:
# special plane: h>=M+max(m,n*s) where M,m are its two block weights;
# c-plane: c>=v+t and c>=nt; triple plane: e>=2s,s+t. Consequently
# 3h^2-2h >= sum(3w^2-2w) for integral weights (split at sum(w)>=h).
# Together with a>=B-(k-1)w the two cubics then give
# 6f >= g-6a^2+11a-6 + sum_L(6w^2-5w).
# The volume bound a^3/16 therefore handles a>=96.
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6
A=95
mid=[]
for U in range(4*A*A):
    m=1 if U==0 else (3+isqrt(1+8*U))//2
    mid.append(m+(C2(m-1)<U))
mid=np.array(mid)
tested=bad=0; ex=[]
for n in range(3,A+2):
    for b in range(A//2+1):
        u,v,d=np.indices((b//2+1,b+1,(A-b)//n+1),dtype=np.int64).reshape(3,-1)
        keep=(u+v<=b)&(2*b+n*d-v<=A)
        u,v,d=u[keep],v[keep],d[keep]
        c=v+d
        low=np.maximum(61,np.maximum(3*b-2*u,2*b+n*d-v))
        baseU=2*(C2(u)+C2(v))
        baseF=(-5*C3(b)-2*n*C3(c)+2*((3*b+1)*C2(u)-4*C3(u+1))+
               2*((2*b+n*c+1)*C2(v)-2*(n+1)*C3(v+1)))
        for s in range(b//n+1):
            js=np.flatnonzero(np.maximum(u,v)+n*s<=b)
            if not len(js): continue
            for t in range(int(np.minimum(d[js],c[js]//n).max())+1):
                ix=js[(d[js]>=t)&(c[js]>=n*t)]
                if not len(ix): continue
                C=c[ix]; U=baseU[ix]+n*n*(5*C2(s)+C2(t))
                k=np.maximum(b-2*n*s,2*C-(2*n+1)*t)
                F=(baseF[ix]+5*n*n*((b+1)*C2(s)-4*n*C3(s+1))+
                   n*n*((2*C+1)*C2(t)-2*(2*n+1)*C3(t+1)))
                M=np.minimum(A,mid[U])
                for e in range(max(2*s,s+t),(A-int(k.min()))//(2*n)+1):
                    lo=np.maximum(low[ix],2*n*e+k)
                    a=np.maximum(lo,M)
                    f=C3(a-1)-a*U+F+2*n**3*e*(5*C2(s)+C2(t))-4*n**3*C3(e)
                    tested+=int(np.maximum(0,A-lo+1).sum())
                    wrong=np.flatnonzero((lo<=A)&(f<0))
                    for j in wrong:
                        i=ix[j]
                        p=(int(a[j]),b,int(c[i]),n*e,int(u[i]),int(v[i]),n*s,n*t)
                        if all(dot(r,p)>=0 for r in R[n]):
                            bad+=1
                            if len(ex)<4: ex.append((n,p,int(f[j])))
print("61<=a<=95, necessary-filter divisors (infinite tail once):",tested,
      "nef negative minima:",bad,"examples:",ex)
```
