```python
from itertools import product, combinations
from functools import reduce
from fractions import Fraction
from math import gcd, comb, ceil
from collections import defaultdict
import numpy as np

def orb(w):
    a,b=w
    return ((a,b),(-b,a-b),(b-a,-a))
def cross(o,p,q):
    return (p[0]-o[0])*(q[1]-o[1])-(p[1]-o[1])*(q[0]-o[0])
def hull(v):
    v=sorted(set(v))
    def chain(v):
        s=[]
        for p in v:
            while len(s)>1 and cross(s[-2],s[-1],p)<=0: s.pop()
            s.append(p)
        return s
    return chain(v)[:-1]+chain(v[::-1])[:-1]
def pick(K):
    es=list(zip(K,K[1:]+K[:1]))
    a=sum(x*v-y*u for (x,y),(u,v) in es)
    b=sum(gcd(x-u,y-v) for (x,y),(u,v) in es)
    return lambda m:(a*m*m+b*m)//2+1
def cv(d,f,i):
    return sum((-1)**k*comb(d+1,k)*f(i-k) for k in range(i+1))
def times(f,p,i):
    return sum(a*f(i-k) for k,a in enumerate(p[:i+1]))
def prism(L,H,p,i):
    return times(lambda k:cv(3,lambda m:(1+H*m)*L(m),k),p,i)
def upper(n,w,H,i):
    tri=orb(w)
    X=pick(hull(orb((2*n,0))+orb((n+1,n))+tri))
    S=pick(hull(orb((n,0))+orb(((n+2)//2,(n+1)//2))+tri))
    A=pick(hull(orb((2*n,0))))
    return (prism(X,H,[1,1,1],i),prism(S,H,[1,2,1],i),
            prism(A,H,[1,1,1],i))
def gaps(E,H,up,i):
    X,S,x=up
    def e(k): return (1,H-1)[k] if k<2 else 0
    B,U=times(e,[1,2,3,2,1],i),times(e,[1,0,1,0,1],i)
    return (E-2*X+B-3*(S-U),E-2*X+B-3*U,
            E+4*x+4*B-3*S-6*U,E+x-2*B)

def bases(n,w):
    D={u+(0,0) for u in orb((2*n,0))}|{(0,0)+u for u in orb((2*n,0))}
    L=D|{u+v for u,v in product(orb(w),repeat=2)}
    return tuple(np.array(sorted(A),dtype=np.int64) for A in (D,L))

# Compute the facet normals of D+L. A facet direction space is
# spanned by three independent differences within the two exposed
# faces, of which r can be chosen from D and 3-r from L.
def normals(D,L):
    def frames(V,r):
        if r==0: return [(np.empty((0,4),dtype=np.int64),None)]
        return [(T[1:]-T[0],T[0]) for ix in combinations(range(len(V)),r+1)
                for T in (V[list(ix)],)]
    def det(A):
        a,b,c=A
        return (a[0]*(b[1]*c[2]-b[2]*c[1])
               +a[1]*(b[2]*c[0]-b[0]*c[2])
               +a[2]*(b[0]*c[1]-b[1]*c[0]))
    out=set()
    for r in range(4):
        for (A,p),(B,q) in product(frames(D,r),frames(L,3-r)):
            X=np.vstack((A,B))
            v=np.array([(-1)**k*det(X[:,[j for j in range(4) if j!=k]])
                        for k in range(4)],dtype=np.int64)
            g=reduce(gcd,v)
            if not g: continue
            v//=g
            for u in (v,-v):
                if p is not None and max(D@u)!=p@u: continue
                if q is not None and max(L@u)!=q@u: continue
                out.add(tuple(u))
    return sorted(out)

# Lower polytope: the cross-section is L at j, D at both far ends
# (with an endpoint section enlarged to L when j=0 or H). On a side
# of height h>0, excluding the L section, write z=ah+b from the D end,
# 0<=a<m and 0<=b<h. Then the section at dilution m is
# (m-a-s)D+(a+s)L, s=b/h. Compute every rational breakpoint for s,
# not a sample grid. For each point in mL, tau is the least u>=0 such
# that the point is in (m-u)D+uL.
def lower(n,w):
    D,L=bases(n,w)
    ns=normals(D,L)
    F=[(v,max(D@v),max(L@v)-max(D@v)) for u in ns
       for v in (np.array(u,dtype=np.int64),)]
    assert all(t>=0 for _,_,t in F)
    counts,initial,events=[1],[0],[{}]
    for m in range(1,5):
        lo=m*L[:,:2].min(axis=0); hi=m*L[:,:2].max(axis=0)
        W=np.array([u for u in product(range(lo[0],hi[0]+1),range(lo[1],hi[1]+1))
                    if u==min(orb(u))],dtype=np.int64)
        i,j=np.triu_indices(len(W))
        wt=np.where(np.all(W==0,axis=1),1,3)
        wt=wt[i]*wt[j]*np.where(i==j,1,2)
        P=np.column_stack((W[i],W[j]))
        num=np.zeros(len(P),dtype=np.int64)
        den=np.ones(len(P),dtype=np.int64)
        for v,d,t in F:
            e=P@v-m*d
            wt[e>m*t]=0
            if t:
                mask=e*den>num*t
                num[mask]=e[mask]; den[mask]=t
        counts.append(int(wt.sum()))
        ok=wt!=0
        num,den,wt=num[ok],den[ok],wt[ok]
        initial.append(int(((m-(num+den-1)//den)*wt).sum()))
        frac=num%den
        ev=defaultdict(int)
        for a,b,count in zip(frac,den,wt):
            if a: ev[Fraction(int(a),int(b))]+=int(count)
        events.append(ev)
    breaks=sorted({Fraction(0)}|{s for ev in events for s in ev})
    mins=[None]*3
    K=initial.copy()
    for s in breaks:
        for m,ev in enumerate(events): K[m]+=ev.get(s,0)
        for i in (2,3,4):
            t=cv(5,K.__getitem__,i)
            if mins[i-2] is None or t<mins[i-2]: mins[i-2]=t
    # Lower_i >= cv(5,L_L,i)+H*min_s cv(5,K_s,i), any j.
    intercept=[cv(5,counts.__getitem__,i) for i in (2,3,4)]
    return len(ns),len(breaks),intercept,mins

W=[(-2,-1),(-1,-2),(-2,-2),(-2,0),(-3,-2),(-3,-1),(-2,-3),(-2,1),
   (-3,-3),(-3,0),(-4,-3),(-4,-1),(-3,-4),(-3,1)]
floor2=[None]*3; slope=[None]*3
for w in W:
    nf,nb,A,B=lower(1,w)
    g=[[[int(p) for p in gaps(A[i-2]+H*B[i-2],H,upper(1,w,H,i),i)]
        for i in (2,3,4)] for H in (2,3)]
    const=[min(row) for row in g[0]]
    step=[min(b-a for a,b in zip(u,v)) for u,v in zip(*g)]
    for i in range(3):
        floor2[i]=const[i] if floor2[i] is None else min(floor2[i],const[i])
        slope[i]=step[i] if slope[i] is None else min(slope[i],step[i])
    print(w,"normals/breaks",nf,nb,"E intercept",A,"E slope",B,
          "gap minima H=2",const,"slope minima",step,flush=True)
print("global degreewise min gap at H=2 and min slope",floor2,slope)
```
