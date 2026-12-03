```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
import numpy as np
from pysat.solvers import Solver

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)]
            + [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1]
            + [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

X,Z=A(1),A(5)
S=[(x,y,z) for x,y in X for z,v in Z if y==v]
P=np.array(S,dtype=np.int64)
N=len(S)
F=[[i+1 for i,(x,y,z) in enumerate(S) if (x,y)==p] for p in X]
F += [[i+1 for i,(x,y,z) in enumerate(S) if (z,y)==p] for p in Z]
top=N
clauses=F.copy()

# A unique spatial secant forbids selecting both endpoints.
dirs=defaultdict(list)
for i,j in combinations(range(N),2):
    a,b,c=(S[j][h]-S[i][h] for h in range(3))
    g=gcd(gcd(a,b),c)
    if (a,b,c)<(0,0,0): g=-g
    dirs[a//g,b//g,c//g].append((i+1,j+1))
pairs=[q[0] for q in dirs.values() if len(q)==1]
clauses.extend([-i,-j] for i,j in pairs)
print("unique-secant exclusions",len(pairs), "incident to top",sum(top in q for q in pairs),flush=True)

# Exact singleton-triangle normals. Count every potential triangle with
# the same normal, including those on different parallel planes.
J,K=np.triu_indices(N,1)
tot=Counter()
owner={}
def keys(i):
    start=int(np.searchsorted(J,i+1))
    v=P[J[start:]]-P[i]
    w=P[K[start:]]-P[i]
    a,b,c=np.cross(v,w).T
    ix=np.flatnonzero((a!=0)&(c!=0))
    a,b,c=a[ix],b[ix],c[ix]
    g=np.gcd(np.gcd(abs(a),abs(b)),abs(c))*np.sign(a)
    a,b,c=a//g,b//g,c//g
    return (a*8192+b+4096)*256+c+128,ix+start

for i in range(N-2):
    k,ij=keys(i)
    val,first,num=np.unique(k,return_index=True,return_counts=True)
    for h,at,n in zip(val.tolist(),first.tolist(),num.tolist()):
        if n==1 and h not in tot:
            idx=ij[at]
            owner[h]=(i+1,int(J[idx])+1,int(K[idx])+1)
        tot[h]+=n
tris=[owner[h] for h,n in tot.items() if n==1]
print("unique-triangle exclusions",len(tris),"incident to top",sum(top in q for q in tris),flush=True)
clauses.extend([-i,-j,-k] for i,j,k in tris)
print("triangle layer signatures",sorted(Counter(tuple(sorted(S[i-1][1] for i in q)) for q in tris).items()),flush=True)

# Endpoint extrema are represented by one-hot minimum and maximum
# selectors, tied to the same point bits in the two shadows.
nextvar=N
def fresh():
    global nextvar
    nextvar+=1
    return nextvar
ext={}
def extrema(axis,p):
    key=(axis,p)
    if key in ext: return ext[key]
    f=sorted((s[2-axis],i+1) for i,s in enumerate(S)
             if (s[axis],s[1])==p)
    ans=[]
    for rev in (False,True):
        acc=[]
        sel=[]
        for h,v in (f[::-1] if rev else f):
            e=fresh()
            clauses.append([-e,v])
            clauses.extend([-e,-u] for u in acc)
            clauses.append([e,-v]+acc)
            sel.append((h,e))
            acc=acc+[v]
        clauses.append([e for h,e in sel])
        ans.append(sel)
    ext[key]=ans
    return ans
def twice(B):
    D=defaultdict(list)
    for p,q in combinations(B,2):
        a,b=q[0]-p[0],q[1]-p[1]
        g=gcd(a,b)
        if b<0 or (b==0 and a<0): p,q,a,b=q,p,-a,-b
        D[a//g,b//g].append((p,q,g))
    return [(d,*t) for d,t in D.items() if len(t)==2]
for axis,B in ((0,X),(2,Z)):
    for _,(p,q,g),(r,s,t) in twice(B):
        for lo in (0,1):
            delta={}
            for scale,u,v in ((t,p,q),(g,r,s)):
                for h,e in extrema(axis,u)[lo]:
                    for H,E in extrema(axis,v)[1-lo]:
                        diff=scale*(H-h)
                        if diff not in delta: delta[diff]=fresh()
                        clauses.append([-e,-E,delta[diff]])
            vv=list(delta.values())
            # At most one scaled difference can be selected.
            prev=None
            for v in vv:
                new=fresh()
                clauses.append([-v,new])
                if prev is not None:
                    clauses.extend(([-prev,new],[-prev,-v]))
                prev=new

print("endpoint selectors and auxiliary vars",nextvar-N,"clauses incl. geometry",len(clauses),flush=True)
with Solver(name="cadical195",bootstrap_with=clauses) as sol:
    ok=sol.solve()
    print("compatible endpoints after singleton exclusions:",ok,flush=True)
    if ok:
        selected={v for v in sol.get_model() if 1<=v<=N}
        print("sample size",len(selected),"fibers by layer:")
        for (x,y),f in zip(X,F):
            h=[S[v-1][2] for v in f if v in selected]
            print((x,y),(min(h),max(h)),len(h))
```
