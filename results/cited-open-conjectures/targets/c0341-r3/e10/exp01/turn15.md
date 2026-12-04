```python
import itertools as it
import math, time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Exhaust all changes of up to three labels around the cut-irreducible
# 23/10 record. Use exact primal boxes to price many survivors at once.
start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
D=B[:,u]^B[:,v]
S=1-2*B
p0=np.array(list(map(int,"432434111134112233132212414344")),dtype=np.int16)
def holes(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b:
            yield tuple(sorted(ix[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])))
        return
    for z in G[b]:
        if z>a and z not in path and all(z not in G[j] for j in path[1:-1]):
            yield from holes(path+[z])
rows=[]
for c in (c for a in G for c in holes([a])):
    for r in range(1,len(c)+1,2):
        for f in it.combinations(c,r):
            row=np.zeros(30,dtype=np.int16)
            row[list(c)]=1; row[list(f)]=-1
            rows.append(row)
R=np.array(rows)
neg=(R<0).sum(axis=1).astype(np.int16)
L0=2*(R@p0)+9*neg
def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
touch=[bits(R[:,i]!=0) for i in range(30)]
bydir={}
for i,j in it.combinations(range(30),2):
    tab=[]
    for sg in (-1,1):
        a=abs(R[:,i]+sg*R[:,j])
        tab.append((bits(a!=0),bits(a==2)))
    bydir[i,j]=tab
H=neg+ D[:2048].astype(np.int16)@R.T
cutbits=[(bits(z==3),bits(z==5)) for z in H]
del H
@lru_cache(None)
def geometry(U):
    h=nx.Graph(); h.add_nodes_from(G); h.add_edges_from(E[i] for i in U)
    if not nx.is_bipartite(h): return None
    col=nx.bipartite.color(h)
    cc={a:min(z) for z in nx.connected_components(h) for a in z}
    loops=[]; par=[]; groups={}
    for i,(a,b) in enumerate(E):
        if i in U: continue
        x,y=sorted((cc[a],cc[b])); sig=col[a]^col[b]
        if x==y: loops.append((i,3 if sig else 1))
        else:
            group=groups.setdefault((x,y),[])
            for j,s in group: par.append((i,j,s^sig))
            group.append((i,sig))
    cuts=tuple(cutbits[d] for d in np.flatnonzero(np.all(D[:2048,list(U)],axis=1)))
    return loops,par,cuts

def ints(xx):
    z=[F(float(x)).limit_denominator(10**6) for x in xx]
    g=math.lcm(*(x.denominator for x in z))
    return g,np.array([int(a*g) for a in z],dtype=object)
@lru_cache(40)
def matrix(U):
    ids=np.flatnonzero(np.all(B[:,u[list(U)]]*B[:,v[list(U)]]==0,axis=1))
    return ids,np.r_[D[ids].T,(1-D[ids]).T]
def price(p):
    U=tuple(np.flatnonzero(p==4)); ids,V=matrix(U)
    rhs=np.r_[2*p,9-2*p].astype(np.int64)
    r=linprog(-np.ones(len(ids)),A_ub=V,b_ub=rhs,A_eq=S[ids].T,b_eq=np.ones(12),method="highs")
    assert r.success
    pos=np.flatnonzero(r.x>1e-9); den,x=ints(r.x[pos])
    m=ids[pos]; lhs=V[:,pos]@x
    assert min(x)>=0 and all(S[m].T@x==den) and all(lhs<=den*rhs)
    g,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(S[ids]@y[:12]+V.T@y[12:])>=g
    T=F(int(sum(x)),den)
    assert T==F(int(sum(y[:12])+rhs@y[12:]),g)
    lo=np.array([(int(z)+2*den-1)//(2*den) for z in lhs[:30]],dtype=np.int16)
    hi=np.array([(9*den-int(z))//(2*den) for z in lhs[30:]],dtype=np.int16)
    assert np.all((lo<=p)&(p<=hi))
    return 2*T/(T-1),lo,hi,y,m,x,den
def expanded(p,y):
    rhs=np.r_[2*p,9-2*p]; a=2*y[:12].copy(); w=y[12:]
    for i,(b,c) in enumerate(E):
        for j in (b,c): a[j]+=w[i]+w[30+i]
    a=np.maximum(a,0); w=2*w
    gcd=math.gcd(*(int(z) for z in np.r_[a,w]))
    a=a//gcd; w=w//gcd
    ends=B[:,u]+B[:,v]; ids=np.flatnonzero(np.all(ends[:,p==4]<2,axis=1))
    W=int(sum(a)+(rhs-1)@w)
    weights=B[ids]@a+((rhs-np.c_[ends[ids],ends[ids]])//2)@w
    j=int(np.argmax(weights))
    return W,int(weights[j]),int(ids[j]),list(map(int,a)),[(i,int(z)) for i,z in enumerate(w) if z]

stats=Counter(); survivors=[]
for k in range(4):
    for ij in it.combinations(range(30),k):
        opts=[tuple(x for x in range(1,5) if x!=p0[i]) for i in ij]
        vals=list(it.product(*opts))
        P=np.tile(p0,(len(vals),1))
        L=np.tile(L0,(len(vals),1))
        for t,i in enumerate(ij):
            P[:,i]=[z[t] for z in vals]
            L+=2*(P[:,i]-p0[i])[:,None]*R[:,i]
        stats[k,"all"]+=len(P)
        ok=np.all(L>=9,axis=1)&(np.sum(P==4,axis=1)>=5)&(np.sum(P==4,axis=1)<=8)
        stats[k,"eligible with 5-8 units"]+=int(sum(ok))
        for p,l in zip(P[ok],L[ok]):
            U=tuple(np.flatnonzero(p==4)); geo=geometry(U)
            assert geo is not None
            loops,par,cuts=geo
            if (not any(p[i]!=want for i,want in loops) and
                not any(p[i]!=2 and p[j]!=2 and (p[i]!=p[j])!=sg for i,j,sg in par)):
                continue
            stats[k,"all partitions fail"]+=1
            l9=bits(l==9); l11=bits(l<=11); l15=bits(l<=15)
            if any(not (a&l11 or b&l15) for a,b in cuts): continue
            stats[k,"also no cut residual"]+=1
            mid=np.flatnonzero((p==2)|(p==3))
            if any(not(l9&touch[i]) for i in mid): continue
            if any(not(l9&a or l11&b) for i,j in it.combinations(mid,2) for a,b in bydir[i,j]):
                continue
            stats[k,"also no one/two-edge midpoint"]+=1
            survivors.append(p.copy())
P=np.array(survivors)
print("exact neighborhood screen",dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)

# For each reconstructed primal its extension inequalities hold on a box
# of profiles. If a box catches another profile, it certifies the same upper
# bound there, even when the new unit skeleton differs.
M=len(P)
remaining=np.ones(M,dtype=bool); rng=np.random.default_rng(4137)
order=rng.permutation(M)
order=np.r_[np.flatnonzero(np.all(P==p0,axis=1)),order]
best=F(0); hist=Counter(); boxes=0
for j in order:
    if not remaining[j]: continue
    if time.monotonic()-start>242: break
    p=P[j]
    chi,lo,hi,y,m,x,den=price(p)
    hist[str(chi)]+=1; boxes+=1
    if chi>best:
        cert=expanded(p,y)
        assert F(cert[0],cert[1])==chi
        best=chi
        print("record",str(chi),"".join(map(str,p)),"expanded lower",cert,
              "terminal-mask numerators",list(zip(map(int,m),map(int,x))),"denominator",den,flush=True)
    remaining&=~np.all((lo<=P)&(P<=hi),axis=1)
    if chi>F(7,3): break
print("unrestricted upper certificates",boxes,"exact optima at box centers",dict(hist),
      "survivors covered",int(sum(~remaining)),"out of",M,
      "maximum on covered survivors",str(best),"complete",not np.any(remaining),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
