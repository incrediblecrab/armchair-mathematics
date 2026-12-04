```python
from math import comb
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Strengthen the dense-fiber pruning bound: before fixing the missing
# root, average the same fiber test over ALL choices of a five-core.
# A global four-probe has the same shattering and anchor probabilities
# in every core/tag split. Enforce each split separately, and keep the
# local rank, shattering and anchor flags from the same five-antichain.
def bits(A): return sum(1<<x for x in A)
def elems(B):
    while B:
        b=B&-B; B-=b
        yield b.bit_length()-1
def subs(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s
def cells(m):
    return [tuple(bits(x for x in range(1<<m) if x&s==u) for u in subs(s))
            for s in range(1<<m)]

cs=cells(5)
rank=[bits(x for x in range(32) if x.bit_count()==i) for i in range(6)]
adj=[bits(y for y in range(x+1,32) if x&y!=x) for x in range(32)]
rec=set()
def gen(F,P):
    sh=bits(s for s in range(32) if all(F&c for c in cs[s]))
    fc=bits(31^x for x in elems(F))
    rec.add((tuple((F&m).bit_count() for m in rank),
             tuple((sh&m).bit_count() for m in rank),
             tuple((sh&F&m).bit_count() for m in rank),
             tuple((sh&fc&m).bit_count() for m in rank)))
    while P:
        x=(P&-P).bit_length()-1;P^=1<<x
        gen(F|(1<<x),P&adj[x])
gen(0,(1<<32)-1)
rec=list(rec)
tc=cells(4)
tm=[bits(x for x in range(16) if x.bit_count()==i) for i in range(5)]
# Tag orbit sufficient statistics. For a tag probe E of size j record
# shattering, E in R, and complement(E) in R jointly.
patterns=set()
for R in range(65536):
    z=bits(s for s in range(16) if all(R&c for c in tc[s]))
    rc=bits(15^x for x in elems(R))
    patterns.add(tuple(tuple((b&m).bit_count() for m in tm) for b in (R,z,z&R,z&rc)))
pat=list(patterns)
print("five-core records / four-tag pattern records",len(rec),len(pat),flush=True)

# Global variables are selection probabilities by rank, shattering
# probabilities by rank, and the anchored-shattered probability at 4.
nv=0; eq=[];ub=[]
def new():
    global nv
    v=nv;nv+=1
    return v
rho=[new() for _ in range(10)]
sigma=[new() for _ in range(5)]
anc=new()
ps=[[new() for r in rec] for t in range(5)]
for t,P in enumerate(ps):
    eq.append(({v:1 for v in P},1))
    for k in range(6):
        d={v:r[0][k] for v,r in zip(P,rec) if r[0][k]}
        d[rho[t+k]]=-comb(5,k)
        eq.append((d,0))
for s in range(5):
    j=4-s
    # Merge columns that agree on everything needed for this s.
    pp={ (p[0],p[1][:j+1],p[2][j],p[3][j]) for p in pat }
    qs=[(p,new()) for p in pp]
    eq.append(({v:1 for p,v in qs},1))
    for t,P in enumerate(ps):
        d={v:p[0][t]*comb(5,s) for p,v in qs if p[0][t]}
        d.update({v:-comb(4,t)*r[1][s] for v,r in zip(P,rec) if r[1][s]})
        eq.append((d,0))
    for a in range(j+1):
        d={v:p[1][a] for p,v in qs if p[1][a]}
        d[sigma[s+a]]=-comb(4,a)
        ub.append((d,0))
    # For a given E, intersect {R shatters E} with {member anchors
    # S union E}. Split by membership of E (or its complement) in R
    # and keep the positive part of each Frechet lower bound.
    for side in (0,1):
        t=j if side==0 else 4-j
        P=ps[t]
        A=[]
        for present in (0,1):
            v0=new();A.append(v0)
            d={v0:-comb(5,s)*comb(4,j)}
            for p,v in qs:
                match=p[2+side] if present else p[1][j]-p[2+side]
                cap=p[0][t] if present else comb(4,t)-p[0][t]
                if match!=cap:d[v]=comb(5,s)*(match-cap)
            for v,r in zip(P,rec):
                count=r[2+side][s] if present else r[0][s if not side else 5-s]-r[2+side][s]
                if count:d[v]=comb(4,j)*count
            ub.append((d,0))
        ub.append(({anc:-1,A[0]:1,A[1]:1},0))
eq.append(({sigma[0]:1},1))
eq.append(({sigma[1]:1},1))
def mat(rows):
    I=[];J=[];V=[]
    for i,(d,b) in enumerate(rows):
        for v,a in d.items():
            I.append(i);J.append(v);V.append(a)
    return coo_matrix((np.array(V,dtype=np.int64),(I,J)),shape=(len(rows),nv)).tocsr()
A=mat(ub);b=np.array([v for _,v in ub],dtype=np.int64)
extra=[({rho[i]:comb(9,i) for i in range(10)},0),({sigma[2]:36},0),({sigma[3]:84},0)]
c=np.zeros(nv,dtype=np.int64)
for v,w in zip(sigma[2:],[63*36,48*84,14*126]): c[v]=w
c[anc]=14*126
for mode in (4,3,2):
    rows=eq+extra[:3 if mode==4 else 2]
    H=mat(rows); g=np.array([v for _,v in rows],dtype=np.int64)
    vals=[]
    for N in range(86,109):
        g[len(eq)]=N;g[len(eq)+1]=35 if mode==2 else 36
        if mode==4:g[-1]=84
        res=linprog(c,A_ub=A,b_ub=b,A_eq=H,b_eq=g,bounds=(0,1),method="highs")
        if not res.success:vals.append(None);continue
        scale=1000000
        y=np.minimum(0,np.rint(res.ineqlin.marginals*scale)).astype(np.int64)
        z=np.rint(res.eqlin.marginals*scale).astype(np.int64)
        red=c*scale-A.T@y-H.T@z
        lower=int(b@y+g@z+np.minimum(red,0).sum())
        vals.append(756-84*N-((-lower)//scale))
    print("smallest missing size / certified lower bounds on 14(6D9-t4), N=86..108",
          mode,vals,flush=True)
```
