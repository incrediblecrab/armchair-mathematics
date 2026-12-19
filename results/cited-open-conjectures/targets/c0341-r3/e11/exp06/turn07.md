```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm, prod
import time
import numpy as np
import networkx as nx
from scipy.optimize import linprog

G=nx.Graph()
for i in range(3):
    j=(i+1)%3
    G.add_edges_from([(i,j),(i+3,j+3),(i,i+3)])
    G.add_edges_from((6+i,v) for v in (i,j,i+3,j+3))
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(u,v): return ix[tuple(sorted((u,v)))]
assert nx.check_planarity(G)[0] and len(E)==21
X=np.array([[(m>>v)&1 for v in range(9)] for m in range(512)],dtype=int)
cross=np.array([X[:,u]^X[:,v] for u,v in E])
cuts=cross[:,:256].T.copy()
S=1-2*X.T
end=np.array([X[:,u]+X[:,v] for u,v in E])
D=np.stack((cross,1-cross),axis=1).reshape(42,512)

def rationals(x):
    return [Fraction(float(t)).limit_denominator(10**7) if abs(t)>1e-10 else Fraction(0) for t in x]

# Price an explicit subdivided graph in both directions. The lower
# certificate is a vertex weighting, with one common weight per path's
# interiors. Alpha is calculated by conditioning on each terminal mask.
def price(q):
    L=np.array([v for a in q for v in (2*a,11-2*a)])
    lp=linprog(-np.ones(512),A_ub=D,b_ub=L,A_eq=S,b_eq=np.ones(9),bounds=(0,None),method="highs-ds")
    assert lp.success
    y=rationals(lp.x)
    den=lcm(*(t.denominator for t in y))
    Y=np.array([int(t*den) for t in y],dtype=np.int64)
    assert np.all(Y>=0) and np.all(S@Y==den) and np.all(D@Y<=den*L)
    total=int(Y.sum())
    upper=Fraction(2*total,total-den)
    length=np.repeat(end,2,axis=0)
    ok=np.all(length[L==1]<=1,axis=0)
    H=np.column_stack([X[ok],((L[:,None]-length[:,ok])//2).T])
    mult=np.r_[np.ones(9,dtype=int),L-1]
    lp=linprog(-mult,A_ub=H,b_ub=np.ones(len(H)),bounds=[(0,None) if t else (0,0) for t in mult],method="highs-ds")
    assert lp.success
    z=rationals(lp.x); d=lcm(*(t.denominator for t in z))
    w=np.array([int(t*d) for t in z]); assert np.all(w>=0)
    W=int(mult@w); A=int((H@w).max())
    lower=Fraction(W,A)
    assert lower<=upper
    return lower,upper,(W,A,w[:9].tolist(),[(i//2,int(L[i]),int(v)) for i,v in enumerate(w[9:]) if v],
                        den,[(m,int(v)) for m,v in enumerate(Y) if v])

examples=['542111545144211231133','421412411111125135411','124351342123121111222',
          '215113311141335423351','541411324143125115442','334435145211431445413',
          '323111241112123214121','313242321114415441313']
best=None
for s in examples:
    low,up,cert=price(list(map(int,s)))
    print("verified independent-set lower and palette upper",s,str(low),str(up),flush=True)
    if low==up and (best is None or low>best[0]): best=(low,s,cert)
print("tight certificate closest among these separated profiles:",best,flush=True)

# Exhaust coherent extrema by the full skeleton of edges labeled 5.
# Shortest even/odd upper-bound walks propagate intervals. All remaining
# profiles are checked in mixed-radix tiles, unless one cut lifts the
# entire box. A lift may contract a zero residual.
cycles=[]
def dfs(C):
    if len(C)>=3 and C[1]<C[-1] and G.has_edge(C[0],C[-1]) and G.subgraph(C).number_of_edges()==len(C):
        cycles.append(tuple(C))
    for v in G[C[-1]]:
        if v>C[0] and v not in C: dfs(C+[v])
for u in range(9): dfs([u])
rows=[]
for C in cycles:
    es=tuple(edge(u,v) for u,v in zip(C,C[1:]+C[:1]))
    for f in range(1,len(C)+1,2):
        for P in combinations(es,f): rows.append((P,tuple(i for i in es if i not in P),(f-1)//2))
ap=np.zeros((len(rows),21),dtype=np.int16); an=ap.copy()
for j,(P,N,h) in enumerate(rows):
    ap[j,list(P)]=1; an[j,list(N)]=1
h=np.array([h for p,n,h in rows],dtype=np.int16)
b4=11*h; lim=(9*h+(cuts@(ap-an).T)).astype(np.int16)
autos=[tuple(edge(a[u],a[v]) for u,v in E) for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
tables=[[[sum(1<<p[7*j+b] for b in range(7) if t>>b&1) for t in range(128)]
         for j in range(3)] for p in autos]
cs=[tuple(np.flatnonzero(row).tolist()) for row in cuts]
print("largest unit skeleton possible:",max(map(len,cs)),flush=True)
pals=[m for m in range(512) if m.bit_count()==4]; full=(1<<126)-1
allow=[[sum(1<<i for i,n in enumerate(pals) if 4-a<=(m&n).bit_count()<=5-a)
        for m in pals] for a in range(6)]
adj=[[(v,edge(u,v)) for v in G[u]] for u in range(9)]
def palette(q):
    u,v=E[q.index(5)]; X0=[-1]*9; X0[u]=0; X0[v]=pals.index(240)
    dom=[full]*9
    for z in (u,v):
        for w,e in adj[z]: dom[w]&=allow[q[e]][X0[z]]
    def rec(rem,dom):
        if not rem: return True
        u=min(rem,key=lambda z:dom[z].bit_count())
        choices=dom[u]; rem=rem-{u}
        while choices:
            bit=choices&-choices; choices-=bit
            m=bit.bit_length()-1; X0[u]=m; t=dom[:]
            for w,e in adj[u]:
                if w in rem: t[w]&=allow[q[e]][m]
            if all(t[w] for w in rem) and rec(rem,t): return True
        return False
    if rec(set(range(9))-{u,v},dom):
        t=[4-(pals[X0[u]]&pals[X0[v]]).bit_count() for u,v in E]
        assert all(ti<=a<=ti+1 for ti,a in zip(t,q))
        return 1,t
    low,up,cert=price(q)
    print("unscaled failure priced exactly:",q,low,up,cert,flush=True)
    if up>Fraction(9,4): raise RuntimeError("inspect independent-set certificate and bounds above")
    # Convert the better palette to exactly 9:4 by adding empty mass.
    den=cert[-2]; maskmass=cert[-1]; tot=sum(v for m,v in maskmass)
    marginal=(tot-den)
    d=marginal
    t=[4*d-8*sum(a for m,a in maskmass if (m>>u)&(m>>v)&1) for u,v in E]
    assert 8*tot<=9*d and all(ti<=a*d<=ti+d for ti,a in zip(t,q))
    return d,t

ends0=np.array([u for u,v in E]); ends1=np.array([v for u,v in E])
def bounds(lo,hi):
    a,b=ends0,ends1
    dist=np.full((18,18),60,dtype=np.int16); np.fill_diagonal(dist,0)
    for i in (0,9):
        j=9-i
        dist[a+i,b+i]=dist[b+i,a+i]=2*hi
        dist[a+i,b+j]=dist[b+j,a+i]=11-2*lo
    for k in range(18): np.minimum(dist,dist[:,k,None]+dist[None,k,:],out=dist)
    if np.min(dist[np.arange(9),9+np.arange(9)])<11: return None
    return np.maximum(lo,(11-dist[a,b+9])//2),np.minimum(hi,dist[a,b]//2)

def repeat(x,p,n):
    out=shift=0
    while n:
        if n&1: out|=x<<shift; shift+=p
        n>>=1
        if n: x|=x<<p; p*=2
    return out

deadline=time.monotonic()+230
class Budget(Exception): pass
def box(lo,hi,ids,st):
    if time.monotonic()>deadline: raise Budget
    # ids includes every cut crossing all units, even if it crosses a 1.
    cc=ids[~np.any(cuts[ids][:,hi==1],axis=1)]
    if not len(cc): return
    lo=np.maximum(lo,1+cuts[cc].min(axis=0)).astype(np.int16)
    z=bounds(lo,hi)
    if z is None: return
    lo,hi=z
    if np.any(lo>hi): return
    mn=ap@lo-an@hi; mx=ap@hi-an@lo
    if np.any(mn>b4): return
    cap=np.minimum(mx,b4)
    if np.any(np.all(lim[ids]>=cap,axis=1)): return
    possible=ids[np.all(lim[ids]>=mn,axis=1)]
    rad=(hi-lo+1).tolist(); vol=prod(rad)
    if vol>65000:
        # Split an edge involved in residual inequalities not automatically
        # implied by eligibility and the current interval bounds.
        js=np.any(lim[possible]<cap,axis=0) if len(possible) else mx>b4
        deg=(ap[js]+an[js]).sum(axis=0)
        i=int(np.argmax((hi-lo)*(1+deg))); mid=(int(lo[i])+int(hi[i]))//2
        l=lo.copy(); h=hi.copy(); l[i]=mid+1; h[i]=mid
        box(lo,h,ids,st); box(l,hi,ids,st); return
    lo=lo.tolist(); hi=hi.tolist(); one=(1<<vol)-1; unit=1; step=[]; L=[]
    for r in rad:
        step.append(unit)
        L.append([repeat(((1<<unit)-1)<<(unit*j),unit*r,vol//(unit*r)) for j in range(r)] if r>1 else [one])
        unit*=r
    J=[tuple([i+1 for i in p if rad[i]>1]+[-i-1 for i in n if rad[i]>1]) for p,n,h in rows]
    @lru_cache(None)
    def le(js,b):
        if b<0: return 0
        if b>=sum(rad[abs(x)-1]-1 for x in js): return one
        x=js[-1]; i=abs(x)-1; r=rad[i]
        val=0
        for j in range(r): val|=L[i][j]&le(js[:-1],b-(j if x>0 else r-1-j))
        return val
    try:
        todo=one
        for j in np.flatnonzero(mx>b4):
            todo&=le(J[j],int(b4[j]-mn[j]))
            if not todo: return
        coherent=0
        optional=[i for i in range(21) if lo[i]==1<hi[i]]
        for m in cc:
            s=todo
            for i in optional:
                if cuts[m,i]: s&=one^L[i][0]
            coherent|=s
            if coherent==todo: break
        todo=coherent
        for m in possible:
            if not todo: return
            s=todo
            for j in np.flatnonzero(lim[m]<cap):
                s&=le(J[j],int(lim[m,j]-mn[j]))
                if not s: break
            todo^=s
        st["irr"]+=todo.bit_count()
        while todo:
            if time.monotonic()>deadline: raise Budget
            a=(todo&-todo).bit_length()-1
            q=[v+(a//u)%r for v,u,r in zip(lo,step,rad)]
            d,t=palette(q); st["integral" if d==1 else "scaled"]+=1
            s=todo
            for i,r in enumerate(rad):
                if r>1:
                    mask=0
                    for j in range(r):
                        if t[i]<=(lo[i]+j)*d<=t[i]+d: mask|=L[i][j]
                    s&=mask
            assert (s>>a)&1
            todo^=s
    finally: le.cache_clear()

start=time.monotonic()
for k in range(max(map(len,cs)),0,-1):
    seen=set()
    for I in cs:
        for J0 in combinations(I,k): seen.add(sum(1<<i for i in J0))
    nlab=len(seen); reps=[]
    while seen:
        b=seen.pop(); x,y,z=b&127,(b>>7)&127,b>>14
        orb={t[0][x]|t[1][y]|t[2][z] for t in tables}
        seen.difference_update(orb); reps.append((b,len(orb)))
    assert sum(w for b,w in reps)==nlab
    # A partial stratum is reported only over fully processed skeletons.
    stats=Counter()
    try:
        for b,w in sorted(reps):
            fixed=[i for i in range(21) if b>>i&1]
            ids=np.flatnonzero(np.all(cuts[:,fixed],axis=1))
            lo=np.ones(21,dtype=np.int16); hi=np.full(21,4,dtype=np.int16)
            lo[fixed]=5; hi[fixed]=5
            st=Counter(); box(lo,hi,ids,st)
            stats.update(orbits=1,labeled_skeletons=w,coherent_irreducible_profiles=w*st["irr"],
                         representative_irreducibles=st["irr"],integral_witnesses=st["integral"],
                         scaled_witnesses=st["scaled"])
    except Budget:
        print("PARTIAL",k,"of",len(reps),"orbits:",dict(stats),flush=True); break
    print("COMPLETE",k,"units:",dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)
```
