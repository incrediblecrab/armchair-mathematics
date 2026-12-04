```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import prod, lcm
from fractions import Fraction
import time
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G=nx.Graph()
for i in range(3):
    j=(i+1)%3
    G.add_edges_from([(i,j),(i+3,j+3),(i,i+3)])
    G.add_edges_from((6+i,v) for v in (i,j,i+3,j+3))
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(u,v): return ix[tuple(sorted((u,v)))]
Cyc=[]
def dfs(C):
    if len(C)>=3 and C[1]<C[-1] and G.has_edge(C[0],C[-1]): Cyc.append(tuple(C))
    for v in G[C[-1]]:
        if v>C[0] and v not in C: dfs(C+[v])
for u in range(9): dfs([u])
def edges(C): return tuple(edge(u,v) for u,v in zip(C,C[1:]+C[:1]))
cuts=[tuple(((m>>u)^(m>>v))&1 for u,v in E) for m in range(256)]
rows=[]
for C in Cyc:
    if G.subgraph(C).number_of_edges()!=len(C): continue
    es=edges(C)
    for f in range(1,len(C)+1,2):
        for P in combinations(es,f):
            rows.append((P,tuple(i for i in es if i not in P),(f-1)//2))
hard=[]
for d in cuts:
    rr=[]
    for j,(P,N,h) in enumerate(rows):
        v=sum(d[i] for i in P)-sum(d[i] for i in N)
        if v<2*h: rr.append((j,v))
    hard.append(rr)
autos=[tuple(edge(a[u],a[v]) for u,v in E) for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
pals=[m for m in range(512) if m.bit_count()==4]
full=(1<<126)-1
allowed=[[sum(1<<j for j,n in enumerate(pals) if 4-q<=(m&n).bit_count()<=5-q)
          for m in pals] for q in range(6)]
adj=[[(v,edge(u,v)) for v in G[u]] for u in range(9)]
bits=np.array([[(m>>v)&1 for m in range(512)] for v in range(9)])
R=np.array([bits[u]*bits[v] for u,v in E])
B=np.vstack([np.ones(512,dtype=int),bits])
printed=False
def color(q):
    global printed
    u,v=E[q.index(5)]
    X=[-1]*9; X[u]=0; X[v]=pals.index(240)
    D=[full]*9
    for z in (u,v):
        for w,e in adj[z]: D[w]&=allowed[q[e]][X[z]]
    def rec(rem,D):
        if not rem: return True
        u=min(rem,key=lambda z:D[z].bit_count())
        choices=D[u]; rem=rem-{u}
        while choices:
            bit=choices&-choices; choices-=bit
            m=bit.bit_length()-1; X[u]=m; T=D[:]
            for w,e in adj[u]:
                if w in rem: T[w]&=allowed[q[e]][m]
            if all(T[w] for w in rem) and rec(rem,T): return True
        return False
    if rec(set(range(9))-{u,v},D):
        t=[4-(pals[X[u]]&pals[X[v]]).bit_count() for u,v in E]
        assert all(ti<=qi<=ti+1 for ti,qi in zip(t,q))
        return t,1
    a=np.array(q)
    lp=linprog(np.zeros(512),A_ub=np.vstack([R,-R]),b_ub=np.r_[5-a,a-4],
               A_eq=B,b_eq=[9]+[4]*9,bounds=(0,None),method="highs-ds")
    if not lp.success:
        print("PRIORITY: unresolved unrestricted LP",q,lp.message,flush=True)
        raise RuntimeError
    w={i:Fraction(float(v)).limit_denominator(10**7) for i,v in enumerate(lp.x) if v>1e-10}
    d=lcm(*(v.denominator for v in w.values()))
    y=np.array([int(w.get(i,0)*d) for i in range(512)],dtype=object)
    assert list(B@y)==[9*d]+[4*d]*9
    t=list(4*d-R@y)
    assert all(ti<=qi*d<=ti+d for ti,qi in zip(t,q))
    if not printed:
        print("first unscaled failure with verified fractional palette",q,d,[(i,int(y[i])) for i in w],flush=True)
        printed=True
    return t,d

@lru_cache(None)
def star(positions,ell):
    # For two spokes x,y, use each fixed boundary arc between their feet.
    # An even arc bounds |x-y|; an odd arc bounds x+y on both sides.
    pairs=[]
    for i,j in combinations(range(len(positions)),2):
        a,b=abs(positions[i]-positions[j]),ell-abs(positions[i]-positions[j])
        if a%2: a,b=b,a
        pairs.append((i,j,a//2,(11-b)//2,(11+b)//2))
    return tuple(t for t in product(range(1,6),repeat=len(positions))
                 if all(abs(t[i]-t[j])<=h and lo<=t[i]+t[j]<=hi for i,j,h,lo,hi in pairs))
def domains(C,es,P):
    lens=[1 if e in P else 2 for e in es]
    ell=sum(lens); s=(ell-11)//2
    pos={C[i]:sum(lens[:i]) for i in range(len(C))}
    groups=[]
    for u in range(9):
        if u in pos: continue
        feet=sorted(v for v in G[u] if v in pos)
        if feet:
            ids=tuple(edge(u,v) for v in feet)
            groups.append((ids,star(tuple(pos[v] for v in feet),ell)))
    for i,(u,v) in enumerate(E):
        if (u in pos)!=(v in pos): continue
        if i in es: lo=hi=5 if i in P else 1
        elif u in pos:
            a=abs(pos[u]-pos[v])
            d=(ell-a if a%2 else a)//2
            lo,hi=max(1,d-s),min(5,d)
        else: lo,hi=1,5
        groups.append(((i,),tuple((j,) for j in range(lo,hi+1))))
    assert sorted(i for ids,opts in groups for i in ids)==list(range(21))
    return groups
def repeat(x,period,n):
    if x==0: return 0
    out=shift=0
    while n:
        if n&1: out|=x<<shift; shift+=period
        n>>=1
        if n: x|=x<<period; period*=2
    return out

def tile(groups,stats):
    vol=prod(len(opts) for ids,opts in groups)
    if not vol: return
    if vol>300000:
        j=max(range(len(groups)),key=lambda j:len(groups[j][1]))
        ids,opts=groups[j]; n=len(opts)
        chunk=max(1,min(n//2,300000//(vol//n)))
        for k in range(0,n,chunk):
            tile(groups[:j]+[(ids,opts[k:k+chunk])]+groups[j+1:],stats)
        return
    # Mixed radix digits are tuples of mutually compatible spoke labels.
    one=(1<<vol)-1; unit=1
    lo=[0]*21; hi=[0]*21; L=[None]*21; decode=[]
    for ids,opts in sorted(groups,key=lambda g:-len(g[1])):
        n=len(opts); period=n*unit
        for j,i in enumerate(ids):
            vals=[a[j] for a in opts]
            lo[i]=min(vals); hi[i]=max(vals)
            if lo[i]==hi[i]: continue
            block=(1<<unit)-1
            base=[0]*6
            for z,v in enumerate(vals): base[v]|=block<<(unit*z)
            L[i]=[repeat(base[v],period,vol//period) for v in range(6)]
        decode.append((ids,opts,unit))
        unit=period
    @lru_cache(None)
    def le(J,b):
        if b<0: return 0
        if b>=sum(hi[abs(x)-1]-lo[abs(x)-1] for x in J): return one
        x=J[-1]; i=abs(x)-1
        val=0
        for v in range(lo[i],hi[i]+1):
            if L[i][v]:
                val|=L[i][v]&le(J[:-1],b-(v-lo[i] if x>0 else hi[i]-v))
        return val
    eligible=one; compiled=[]
    for P,N,h in rows:
        base=sum(lo[i] for i in P)-sum(hi[i] for i in N)
        J=tuple([i+1 for i in P if lo[i]<hi[i]]+[-i-1 for i in N if lo[i]<hi[i]])
        cap=sum(hi[abs(x)-1]-lo[abs(x)-1] for x in J)
        if 11*h-base<cap:
            eligible&=le(J,11*h-base)
            if not eligible: le.cache_clear(); return
        compiled.append((J,9*h-base,cap))
    todo=eligible
    fixed=[i for i in range(21) if lo[i]==5]
    possible=[i for i in range(21) if hi[i]==5 and lo[i]<5]
    for m,d in enumerate(cuts):
        if not todo: break
        if not all(d[i] for i in fixed): continue
        take=todo
        for i in possible:
            if not d[i]: take&=one^L[i][5]
        if not take: continue
        for j,v in hard[m]:
            J,b,cap=compiled[j]
            if b+v<cap:
                take&=le(J,b+v)
                if not take: break
        todo^=take
    stats["eligible"]+=eligible.bit_count()
    stats["irreducible"]+=todo.bit_count()
    while todo:
        a=(todo&-todo).bit_length()-1
        q=lo[:]
        for ids,opts,unit in decode:
            for i,v in zip(ids,opts[(a//unit)%len(opts)]): q[i]=v
        t,d=color(q)
        stats["integral" if d==1 else "fractional"]+=1
        take=todo
        for i in range(21):
            if lo[i]!=hi[i]:
                ok=0
                for v in range(lo[i],hi[i]+1):
                    if t[i]<=v*d<=t[i]+d: ok|=L[i][v]
                take&=ok
        assert (take>>a)&1
        todo^=take
    le.cache_clear()

start=time.monotonic()
for n,f in [(8,3),(7,3),(6,1),(8,1),(7,1)]:
    seen=set(); faces=[]
    for C in sorted(c for c in Cyc if len(c)==n):
        es=edges(C)
        for P in combinations(es,f):
            N=tuple(i for i in es if i not in P)
            key=tuple(sorted(P)),tuple(sorted(N))
            if key in seen: continue
            orb={(tuple(sorted(h[i] for i in P)),tuple(sorted(h[i] for i in N))) for h in autos}
            seen.update(orb); faces.append((C,es,P,len(orb)))
    stats=Counter()
    for C,es,P,w in faces:
        if time.monotonic()-start>235: break
        S=Counter(); groups=domains(C,es,P); tile(groups,S)
        stats.update(orbits=1,labeled_faces=w,eligible_pairs=w*S["eligible"],
                     irreducible_pairs=w*S["irreducible"],irreducible_on_reps=S["irreducible"],
                     integral_witnesses=S["integral"],fractional_witnesses=S["fractional"])
        stats["max_compressed_box"]=max(stats["max_compressed_box"],prod(len(t) for _,t in groups))
        if stats["orbits"]%250==0: print((n,f),dict(stats),flush=True)
    print("RESULT",n,f,"of",len(faces),"orbits:",dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)
    if stats["orbits"]<len(faces): break
```
