```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)]
            + [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1]
            + [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

X,Z=A(1),A(5)
S=[(x,y,z) for x,y in X for z,v in Z if y==v]
N=len(S); P=np.array(S,dtype=np.int64)
clock=monotonic()
sol=Solver(name="cadical195")
nv=N
def fresh():
    global nv
    nv+=1
    return nv
def cl(*l): sol.add_clause(l)
true=fresh(); cl(true)
memo={}
def gate(kind,vs):
    vs=set(vs)
    if kind=="and":
        return -gate("or",(-v for v in vs))
    if true in vs or any(-v in vs for v in vs): return true
    vs.discard(-true)
    if not vs: return -true
    if len(vs)==1: return next(iter(vs))
    key=tuple(sorted(vs))
    if key not in memo:
        r=memo[key]=fresh()
        for v in key: cl(-v,r)
        cl(-r,*key)
    return memo[key]
def parity(vs):
    odd=set(); flip=False
    for v in vs:
        if v<0: v=-v; flip=not flip
        if v==true: flip=not flip
        else: odd.symmetric_difference_update((v,))
    a=sorted(odd)
    if not a: return true if flip else -true
    x=a[0]
    for y in a[1:]:
        r=fresh()
        cl(x,y,-r); cl(-x,-y,-r); cl(x,-y,r); cl(-x,y,r)
        x=r
    return -x if flip else x

F={(axis,p):sorted((s[2-axis],i+1) for i,s in enumerate(S)
                   if (s[axis],s[1])==p)
   for axis,B in ((0,X),(2,Z)) for p in B}
for f in F.values(): cl(*(v for h,v in f))
cl(-parity(range(1,N+1)))
for ax,B in ((0,X),(2,Z)):
    D=defaultdict(list)
    for p,q in combinations(B,2):
        a,b=q[0]-p[0],q[1]-p[1]
        g=gcd(a,b)
        if b<0 or (b==0 and a<0): p,q,a,b=q,p,-a,-b
        D[a//g,b//g].append((p,q,g))
    for ch in D.values():
        if len(ch)!=2: continue
        (p,q,g),(r,s,t)=ch
        co=defaultdict(list)
        for u,v,scale in ((p,q,t),(r,s,g)):
            for h,i in F[ax,u]:
                for H,j in F[ax,v]:
                    co[scale*(H-h)].append(gate("and",(i,j)))
        for vs in co.values(): cl(-parity(vs))

def pgcd(a,b):
    while b:
        while a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a
def div(a,b):
    q=0
    while a:
        d=a.bit_length()-b.bit_length(); assert d>=0
        q|=1<<d; a^=b<<d
    return q
def catalog(c):
    cells=defaultdict(list)
    for i,(x,y,z) in enumerate(S,1): cells[y,x+c*z].append(i)
    V={p:gate("or",vs) for p,vs in cells.items()}
    H={y:sorted(h for Y,h in V if Y==y) for y in (-1,0,1,2)}
    B,M=H[-1],H[0]
    G=[(x,z) for x,y,z in S if y==-1]
    requirements=[sum(1<<B.index(x+c*z) for x,z in G if (x,z)[j]==v)
                  for j in (0,1) for v in sorted({p[j] for p in G})]
    groups=defaultdict(list); pos={}; neg={}
    bit=lambda h:1<<(150+h)
    mid=sum(map(bit,M))
    for u in range(1,1<<len(B)):
        if not all(u&r for r in requirements): continue
        ev=sum(((u>>(2*i))&1)<<i for i in range((len(B)+1)//2))
        od=sum(((u>>(2*i+1))&1)<<i for i in range(len(B)//2))
        d=pgcd(ev,od)
        groups[div(ev,d),div(od,d)].append(u)
        pos[u]=sum(bit(h) for i,h in enumerate(B) if u>>i&1)
        neg[u]=sum(bit(-h) for i,h in enumerate(B) if u>>i&1)
    bs=sorted({(h-k)//(Y-y) for y,Y in combinations(sorted(H),2)
               for h in H[y] for k in H[Y] if (h-k)%(Y-y)==0},
              key=lambda b:(-abs(b),b))
    ts=[bit(H[2][0]+2*b) for b in bs]
    def insert(rows,e):
        while e>1:
            j=e.bit_length()-1
            if not rows[j]: rows[j]=e; return True
            e^=rows[j]
        return not e
    sels={}
    for vs in groups.values():
        for u in vs:
            ls=[pos[u]>>b if b>=0 else pos[u]<<-b for b in bs]
            for v in vs:
                rows=[0]*210
                insert(rows,mid|((1+u.bit_count()+v.bit_count())&1))
                for b,T,L in zip(bs,ts,ls):
                    R=neg[v]<<b if b>=0 else neg[v]>>-b
                    O=L|R
                    if not insert(rows,((O|T)&mid)|(((L&R).bit_count()+bool(O&T))&1)): break
                else:
                    sel=sels[u,v]=fresh()
                    for i,h in enumerate(B):
                        for m,k in ((u,V[-1,h]),(v,V[1,-h])):
                            cl(-sel,k if m>>i&1 else -k)
                    # Reduce pivots to expressions in free boundary bits.
                    for i,h in enumerate(M):
                        p=bit(h); j=p.bit_length()-1
                        if not rows[j]: continue
                        for t in range(j+1,len(rows)):
                            if rows[t]&p: rows[t]^=rows[j]
                    for eq in filter(None,rows):
                        val=parity(V[0,h] for h in M if bit(h)&eq)
                        cl(-sel,val if eq&1 else -val)
    cl(*sels.values())
    return sels
L,R=catalog(-1),catalog(1)
print("exact affine pencil domains",len(L),len(R),"vars",nv,flush=True)

# For each rare normal through an apex triangle, encode the parity
# correction left after N and all secant-line losses have been removed.
# In Boolean ANF this is precisely the sum of all occupied noncollinear
# subsets of size >=3 in one level. A whole collinear subset contributes
# nothing. This also handles four or more points of one level.
J,K=np.triu_indices(N-1,1)
a,b,c=np.cross(P[J]-P[-1],P[K]-P[-1]).T
ok=(a!=0)&(c!=0)
def pack(a,b,c):
    g=np.gcd(np.gcd(abs(a),abs(b)),abs(c))*np.sign(a)
    a,b,c=a//g,b//g,c//g
    assert np.all((abs(b)<4096)&(abs(c)<128))
    return (a*8192+b+4096)*256+c+128
wanted=np.unique(pack(a[ok],b[ok],c[ok]))
J,K=np.triu_indices(N,1)
data=defaultdict(list); dropped=set()
limit=10
for i in range(N-2):
    k=int(np.searchsorted(J,i+1))
    a,b,c=np.cross(P[J[k:]]-P[i],P[K[k:]]-P[i]).T
    ix=np.flatnonzero((a!=0)&(c!=0))
    key=pack(a[ix],b[ix],c[ix])
    hits=np.flatnonzero(np.isin(key,wanted))
    for q in hits:
        h=int(key[q])
        if h in dropped: continue
        j=k+ix[q]
        ts=data[h]
        ts.append((i+1,int(J[j])+1,int(K[j])+1))
        if len(ts)>limit:
            dropped.add(h); del data[h]
print("apex normals",len(wanted),"with <=10 potential triangles",
      sorted(Counter(map(len,data.values())).items()),flush=True)
for h,ts in data.items():
    c=h%256-128; b=(h//256)%8192-4096; a=(h//256)//8192
    levels=defaultdict(list)
    for tri in ts:
        x,y,z=S[tri[0]-1]
        levels[a*x+b*y+c*z].append(frozenset(tri))
    terms=[]
    for tris in levels.values():
        pts=sorted(set.union(*(set(t) for t in tris)))
        for k in range(3,len(pts)+1):
            for vs in combinations(pts,k):
                if any(t.issubset(vs) for t in tris):
                    # The apex is forced in every branch.
                    terms.append(gate("and",(v for v in vs if v!=N)))
    cl(-parity(terms))
print("apex constraints compiled","vars",nv,"seconds",round(monotonic()-clock,2),flush=True)

# Try every compatible joint outer endpoint/mask branch independently;
# a conflict-budget exit is UNKNOWN, not a closed branch.
G=[(x,z) for x,y,z in S if y==-1]
Bs=[sorted({x+c*z for x,z in G}) for c in (-1,1)]
M=[(x,z,Bs[0].index(x-z),Bs[1].index(x+z)) for x,z in G]
def covers(u,v):
    sub=[p for p in M if (u>>p[2])&(v>>p[3])&1]
    return (len({p[0] for p in sub})==4 and len({p[1] for p in sub})==12
            and len({p[2] for p in sub})==u.bit_count()
            and len({p[3] for p in sub})==v.bit_count())
cases=[(l,r) for l in L for r in R if covers(l[0],r[0]) and covers(l[1],r[1])]
cases.sort(key=lambda lr:sum(x.bit_count() for pair in lr for x in pair))
result=Counter(); ex={}
for l,r in cases:
    sol.conf_budget(1800)
    ans=sol.solve_limited(assumptions=[L[l],R[r]])
    result[str(ans)]+=1
    if str(ans) not in ex: ex[str(ans)]=(l,r)
    if ans is False: cl(-L[l],-R[r])
    if sum(result.values())%50==0:
        print("branch progress",dict(result),round(monotonic()-clock,1),flush=True)
    if monotonic()-clock>235: break
print("total geometric branches",len(cases),"processed",dict(result),"examples",ex)
sol.delete()
```
