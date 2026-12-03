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
N=len(S)
clock=monotonic()
sol=Solver(name="cadical195")
nv=N
def fresh():
    global nv
    nv+=1
    return nv
def cl(*vs): sol.add_clause(vs)
T=fresh(); cl(T); cl(N)
memo={}
def OR(vs):
    s=set(vs)
    if T in s or any(-v in s for v in s): return T
    s.discard(-T)
    if not s: return -T
    if len(s)==1: return s.pop()
    k=tuple(sorted(s))
    if k not in memo:
        r=memo[k]=fresh()
        for v in k: cl(-v,r)
        cl(-r,*k)
    return memo[k]
def AND(vs): return -OR(-v for v in vs)
def even(vs,guard=None):
    s=set(); flip=False
    for v in vs:
        if v<0: v=-v; flip=not flip
        if v==T: flip=not flip
        else: s.symmetric_difference_update((v,))
    a=sorted(s)
    if not a:
        if flip: cl(*([] if guard is None else [-guard]))
        return
    x=a[0]
    for y in a[1:-1]:
        t=fresh()
        cl(x,y,-t); cl(-x,-y,-t); cl(x,-y,t); cl(-x,y,t)
        x=t
    g=[] if guard is None else [-guard]
    if len(a)==1: cl(*g,x if flip else -x)
    else:
        y=-a[-1] if flip else a[-1]
        cl(*g,x,-y); cl(*g,-x,y)

F={(ax,p):[i for i,s in enumerate(S,1) if (s[ax],s[1])==p]
   for ax,B in ((0,X),(2,Z)) for p in B}
for f in F.values(): cl(*f)
even(range(1,N+1))

# Construct the two pencil catalogs, retaining the exact affine equations
# for each surviving middle mask rather than enumerating its solutions.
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
def insert(rows,e):
    while e>1:
        j=e.bit_length()-1
        if not rows[j]: rows[j]=e; return True
        e^=rows[j]
    return not e
def cells(a,c):
    G=defaultdict(list)
    for i,(x,y,z) in enumerate(S,1): G[y,a*x+c*z].append(i)
    return {p:OR(v) for p,v in G.items()}
def catalog(c):
    V=cells(1,c)
    H={y:sorted(h for Y,h in V if Y==y) for y in (-1,0,1,2)}
    B,M=H[-1],H[0]
    grid=[(x,z) for x,y,z in S if y==-1]
    req=[sum(1<<B.index(x+c*z) for x,z in grid if (x,z)[j]==v)
         for j in (0,1) for v in {p[j] for p in grid}]
    groups=defaultdict(list); pos={}; neg={}
    bit=lambda h:1<<(150+h)
    mid=sum(map(bit,M))
    for u in range(1,1<<len(B)):
        if not all(u&r for r in req): continue
        ev=sum(((u>>(2*i))&1)<<i for i in range((len(B)+1)//2))
        od=sum(((u>>(2*i+1))&1)<<i for i in range(len(B)//2))
        d=pgcd(ev,od); groups[div(ev,d),div(od,d)].append(u)
        pos[u]=sum(bit(h) for i,h in enumerate(B) if u>>i&1)
        neg[u]=sum(bit(-h) for i,h in enumerate(B) if u>>i&1)
    bs=sorted({(h-k)//(Y-y) for y,Y in combinations(sorted(H),2)
               for h in H[y] for k in H[Y] if (h-k)%(Y-y)==0},
              key=lambda b:(-abs(b),b))
    ts=[bit(H[2][0]+2*b) for b in bs]
    sels={}
    for vs in groups.values():
        for u in vs:
            ls=[pos[u]>>b if b>=0 else pos[u]<<-b for b in bs]
            for v in vs:
                rows=[0]*210
                insert(rows,mid|((1+u.bit_count()+v.bit_count())&1))
                for b,t,l in zip(bs,ts,ls):
                    r=neg[v]<<b if b>=0 else neg[v]>>-b
                    o=l|r
                    if not insert(rows,((o|t)&mid)|(((l&r).bit_count()+bool(o&t))&1)): break
                else:
                    g=sels[u,v]=fresh()
                    for i,h in enumerate(B):
                        for m,k in ((u,V[-1,h]),(v,V[1,-h])):
                            cl(-g,k if m>>i&1 else -k)
                    for i,h in enumerate(M):
                        p=bit(h); j=p.bit_length()-1
                        if rows[j]:
                            for k in range(j+1,len(rows)):
                                if rows[k]&p: rows[k]^=rows[j]
                    for eq in filter(None,rows):
                        even([V[0,h] for h in M if bit(h)&eq]+([T] if eq&1 else []),g)
    cl(*sels.values())
    return B,sels
BL,L=catalog(-1); BR,R=catalog(1)
grid=[(x,z,BL.index(x-z),BR.index(x+z)) for x,y,z in S if y==-1]
def covers(u,v):
    ss=[p for p in grid if (u>>p[2])&(v>>p[3])&1]
    return [len({p[j] for p in ss}) for j in range(4)]==[4,12,u.bit_count(),v.bit_count()]
cases=[(l,r) for l in L for r in R if covers(l[0],r[0]) and covers(l[1],r[1])]
assert len(cases)==557
print("joint catalog branches",len(cases),flush=True)

# Every spatial secant direction, including the twice-shadow coefficient
# equations. A line with k selected points loses k-1 if k>0, not C(k,2).
def loss(vs):
    v=sorted(vs)
    if len(v)==2: return [AND(v)]
    return [AND((OR(v[:j]),v[j])) for j in range(1,len(v))]
lines=defaultdict(lambda:defaultdict(set))
for (i,p),(j,q) in combinations(enumerate(S,1),2):
    a,b,c=(q[k]-p[k] for k in range(3))
    g=gcd(gcd(a,b),c)
    if (a,b,c)<(0,0,0): g=-g
    a,b,c=a//g,b//g,c//g
    x,y,z=p
    line=(a*y-b*x,a*z-c*x) if a else ((x,b*z-c*y) if b else (x,y))
    lines[a,b,c][line].update((i,j))
for lines_d in lines.values():
    even(t for vs in lines_d.values() for t in loss(vs))
print("full secant-direction equations",len(lines),"vars",nv,flush=True)
del lines

# Four more complete normal pencils: direct parity of occupied levels,
# with a generic member and all pair meetings in the parameter b.
for a,c in ((2,-1),(2,1),(1,-2),(1,2)):
    V=cells(a,c); even(V.values())
    meetings=defaultdict(lambda:defaultdict(set))
    for (y,h),(Y,H) in combinations(sorted(V),2):
        if y==Y: continue
        b,d=h-H,Y-y; g=gcd(b,d); b//=g; d//=g
        meetings[b,d][d*h+b*y].update((V[y,h],V[Y,H]))
    for ls in meetings.values():
        even(t for vs in ls.values() for t in loss(vs))
    print("added pencil",(a,c),len(meetings),flush=True)

# On top of exact line parity use singleton and double triangle normals
# throughout, and apex normals having up to ten potential triangles.
P=np.array(S,dtype=np.int64)
def pack(a,b,c):
    g=np.gcd(np.gcd(abs(a),abs(b)),abs(c))*np.sign(a)
    a,b,c=a//g,b//g,c//g
    assert np.all((abs(b)<4096)&(abs(c)<128))
    return (a*8192+b+4096)*256+c+128
J,K=np.triu_indices(N-1,1)
a,b,c=np.cross(P[J]-P[-1],P[K]-P[-1]).T
ok=(a!=0)&(c!=0); apex=set(pack(a[ok],b[ok],c[ok]).tolist())
J,K=np.triu_indices(N,1)
data={}; dropped=set()
for i in range(N-2):
    k=int(np.searchsorted(J,i+1))
    a,b,c=np.cross(P[J[k:]]-P[i],P[K[k:]]-P[i]).T
    ix=np.flatnonzero((a!=0)&(c!=0))
    key=pack(a[ix],b[ix],c[ix])
    perm=key.argsort()
    val,at,num=np.unique(key[perm],return_index=True,return_counts=True)
    for h,s,n in zip(val.tolist(),at.tolist(),num.tolist()):
        if h in dropped: continue
        q=data.setdefault(h,[])
        if len(q)+n>(10 if h in apex else 2):
            del data[h]; dropped.add(h); continue
        for p in perm[s:s+n]:
            j=k+ix[p]; q.append((i+1,int(J[j])+1,int(K[j])+1))
hist=Counter()
for h,ts in data.items():
    hist[len(ts)]+=1
    if len(ts)==1: cl(*(-i for i in ts[0])); continue
    if len(ts)==2:
        for a,b in (ts,ts[::-1]):
            for v in set(b)-set(a): cl(*(-i for i in a),v)
        continue
    c=h%256-128; b=(h//256)%8192-4096; a=(h//256)//8192
    levels=defaultdict(list)
    for tri in ts:
        x,y,z=S[tri[0]-1]; levels[a*x+b*y+c*z].append(frozenset(tri))
    terms=[]
    for tris in levels.values():
        pts=sorted(set().union(*tris))
        for k in range(3,len(pts)+1):
            for vs in combinations(pts,k):
                if any(t.issubset(vs) for t in tris):
                    terms.append(AND(i for i in vs if i!=N))
    even(terms)
print("triangle-normal constraints",sorted(hist.items()),"vars",nv,
      "setup seconds",round(monotonic()-clock,2),flush=True)
del data,dropped

cases.sort(key=lambda lr:sum(x.bit_count() for pair in lr for x in pair))
for budget in (2500,30000,200000):
    unresolved=[]; models=[]; closed=0
    for ix,(l,r) in enumerate(cases):
        sol.conf_budget(budget)
        ans=sol.solve_limited(assumptions=[L[l],R[r]])
        if ans is False:
            cl(-L[l],-R[r]); closed+=1
        elif ans is None:
            unresolved.append((l,r))
        else:
            models.append((l,r))
            if len(models)==1:
                selected={i for i in sol.get_model() if 1<=i<=N}
                print("first actual SAT relaxation model",l,r,len(selected),
                      [hex(sum(1<<j for j,i in enumerate(F[0,p]) if i in selected)) for p in X],
                      flush=True)
        if ix%75==74:
            print("budget",budget,"processed",ix+1,"closed",closed,"SAT",len(models),
                  "unknown",len(unresolved),"seconds",round(monotonic()-clock,1),flush=True)
        if monotonic()-clock>240:
            unresolved+=cases[ix+1:]; break
    print("budget",budget,"closed now",closed,"SAT",len(models),"unresolved",len(unresolved),
          "SAT branch labels",models[:12],"unknown labels",unresolved[:12],flush=True)
    cases=unresolved
    if not cases or monotonic()-clock>240: break
sol.delete()
```
