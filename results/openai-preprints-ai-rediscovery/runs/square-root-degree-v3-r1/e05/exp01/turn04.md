```python
from math import comb
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix, csr_matrix

def ch(n,k): return comb(n,k) if 0<=k<=n else 0
def K(n,j,k): return sum((-1)**s*ch(j,s)*ch(n-j,k-s) for s in range(k+1))
N=[0,6,33,58,26,100,687,1716]
N += [ch(14,k)-N[14-k] for k in range(8,15)]
sizes=(7,1,5,1)
types=((2,-16,14,0),(4,-24,20,0),(3,-18,31,1),(3,-14,27,1))

# H[mask][l] counts negative l-subsets containing that mask.
# The alternating r-fold difference factors as 2^r times the Walsh coface polynomial.
def extend(r,H,coeff):
    full=(1<<r)-1; z=[0]*r
    H={**H,full:z}
    for k in range(15-r):
        D=sum(v*K(14-r,d-r,k) for d,v in coeff)
        if (D*(1<<r))%32:return
        rhs=-(D*(1<<r)//32)
        for mask in range(full):
            t=mask.bit_count()
            rhs-=(-1)**t*sum(ch(t,b)*H[mask][k+b] for b in range(t+1))
        z.append((-1)**r*rhs-sum(ch(r,b)*z[k+b] for b in range(r)))
        l=k+r
        for b in range(full+1):
            c=sum((-1)**((u^b).bit_count())*H[u][l] for u in range(full+1) if u&b==b)
            if not 0<=c<=ch(14-r,l-b.bit_count()):return
    return tuple(z)
H=[extend(1,{0:N},list(zip([1,3,5],t[:3]))) for t in types]
pairs=[]; by={}
for i,j in combinations_with_replacement(range(4),2):
    by[i,j]=[]
    if i==j and sizes[i]<2:continue
    for b,e in product(range(-22,11),range(2)):
        c=8*(types[i][3]+types[j][3]-e)-b
        z=extend(2,{0:N,1:H[i],2:H[j]},[(3,b),(5,c)])
        if z:
            by[i,j].append(len(pairs));pairs.append((i,j,b,c,z))
print("pairs",[(k,[(pairs[p][2],pairs[p][3]) for p in v]) for k,v in by.items()],flush=True)
trip=[]
for i,j,k in combinations_with_replacement(range(4),3):
    if any(v>sizes[t] for t,v in Counter([i,j,k]).items()):continue
    for p,q,r in product(by[i,j],by[i,k],by[j,k]):
        U={0:N,1:H[i],2:H[j],4:H[k],3:pairs[p][4],5:pairs[q][4],6:pairs[r][4]}
        s=sum(types[t][3] for t in (i,j,k))-sum(U[x][2] for x in (3,5,6))
        for a,w in product(range(-4,4),range(2)):
            c=4*(s+w)-a
            z=extend(3,U,[(3,a),(5,c)])
            if z:trip.append(((i,j,k),(p,q,r),a,c,z))
print("triple states",len(trip),Counter((x[2],x[3]) for x in trip),flush=True)

m=len(pairs); dim=m+len(trip)
# Constraints accumulated sparsely; balance flag counts at vertices and pairs.
rows={}; targets={}
def term(key,j,v):
    if key not in rows:rows[key]=Counter()
    rows[key][j]+=v
for p,(i,j,b,c,z) in enumerate(pairs):
    term(('pair',i,j),p,1)
    targets['pair',i,j]=sizes[i]*(sizes[j]-(i==j))//(1+(i==j))
    for t in (i,j):
        for d,y,tgt in [(0,b,2*types[t][1]),(1,c,4*types[t][2])]+[
                         (l,z[l],(l-1)*H[t][l]) for l in range(2,8)]:
            term(('vertex',t,d),p,y);targets['vertex',t,d]=sizes[t]*tgt
    for t in range(4):term(('op',p,t),p,-(sizes[t]-(t==i)-(t==j)))
    for d,y in [(0,b),(1,3*c)]+[(l,(l-2)*z[l]) for l in range(3,8)]:
        term(('edge',p,d),p,-y)
for v,((i,j,k),ps,a,c,z) in enumerate(trip,m):
    for p,t in zip(ps,(k,j,i)):
        term(('op',p,t),v,1)
        for d,y in [(0,a),(1,c)]+[(l,z[l]) for l in range(3,8)]:
            term(('edge',p,d),v,y)
A=lil_matrix((len(rows),dim)); y=[]
for idx,(key,row) in enumerate(rows.items()):
    for j,c in row.items():A[idx,j]=c
    y.append(targets.get(key,0))
A=A.tocsr()
obj=np.array([0]*m+[a*(a+1) for _,_,a,_,_ in trip])
lp=linprog(obj,A_eq=A,b_eq=y,bounds=(0,None),method='highs')
print("flag LP",lp.status,lp.message,"minimum cubic defect",lp.fun,flush=True)
if lp.success:
    sol=milp(obj,integrality=np.ones(dim),bounds=Bounds(np.zeros(dim),np.full(dim,np.inf)),
             constraints=LinearConstraint(A,y,y),options={'time_limit':90,'mip_rel_gap':0})
    print("integer flags",sol.status,sol.fun,sol.get('mip_dual_bound'),flush=True)
    if sol.x is not None:
        print("pair counts",[(pairs[p][:4],round(sol.x[p])) for p in range(m) if sol.x[p]>.1])
        print("cubic distribution",[(t,round(sum(sol.x[m+v] for v,x in enumerate(trip) if x[2]==t))) for t in range(-4,4)])
```
