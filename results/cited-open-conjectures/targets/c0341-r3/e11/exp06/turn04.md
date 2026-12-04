```python
import time
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import prod, lcm
from fractions import Fraction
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
cycles=[]
def dfs(C):
    if len(C)>=3 and C[1]<C[-1] and G.has_edge(C[0],C[-1]): cycles.append(tuple(C))
    for v in G[C[-1]]:
        if v>C[0] and v not in C: dfs(C+[v])
for u in range(9): dfs([u])
def edges(C): return tuple(edge(u,v) for u,v in zip(C,C[1:]+C[:1]))
cuts=np.array([[((m>>u)^(m>>v))&1 for u,v in E] for m in range(256)],dtype=np.int16)
rows=[]
for C in cycles:
    if G.subgraph(C).number_of_edges()!=len(C): continue
    es=edges(C)
    for f in range(1,len(C)+1,2):
        for P in combinations(es,f):
            N=tuple(i for i in es if i not in P)
            h=(f-1)//2
            cd=cuts[:,P].sum(axis=1)-cuts[:,N].sum(axis=1)
            rows.append((P,N,h))
cd=np.array([[sum(int(d[i]) for i in P)-sum(int(d[i]) for i in N)
              for P,N,h in rows] for d in cuts],dtype=np.int16)
hs=np.array([h for p,n,h in rows])
autos=[tuple(edge(a[u],a[v]) for u,v in E) for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
pals=[m for m in range(512) if m.bit_count()==4]
full=(1<<len(pals))-1
allowed=[[sum(1<<j for j,n in enumerate(pals) if 4-q<=(m&n).bit_count()<=5-q)
          for m in pals] for q in range(6)]
adj=[[(v,edge(u,v)) for v in G[u]] for u in range(9)]
bits=np.array([[(m>>v)&1 for m in range(512)] for v in range(9)])
R=np.array([bits[u]*bits[v] for u,v in E])
B=np.vstack([np.ones(512,dtype=int),bits])
bestweak=None
def palette(q):
    global bestweak
    # Anchor one disjoint pair, which is WLOG under a palette permutation.
    i=q.index(5); u,v=E[i]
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
        print("PRIORITY: unrestricted LP not feasible; requires exact lower bound",q,lp.message,flush=True)
        raise RuntimeError("inspect this profile")
    w={i:Fraction(float(v)).limit_denominator(10**7) for i,v in enumerate(lp.x) if v>1e-10}
    d=lcm(*(v.denominator for v in w.values()))
    y=np.array([int(w.get(i,0)*d) for i in range(512)],dtype=object)
    assert list(B@y)==[9*d]+[4*d]*9
    t=list(4*d-R@y)
    assert all(ti<=qi*d<=ti+d for ti,qi in zip(t,q))
    if bestweak is None:
        bestweak=(q,[(i,int(y[i])) for i in w],d)
        print("first exact unscaled failure, fractional certificate",bestweak,flush=True)
    return t,d

def repeat(x,period,n):
    out=0; shift=0
    while n:
        if n&1: out|=x<<shift; shift+=period
        n>>=1
        if n: x|=x<<period; period*=2
    return out

def runface(C,es,P):
    n=len(C); lens=[1 if i in P else 2 for i in es]; ell=sum(lens); s=(ell-11)//2
    pos={C[i]:sum(lens[:i]) for i in range(n)}
    lo=[]; hi=[]
    for i,(u,v) in enumerate(E):
        if i in es:
            a=b=5 if i in P else 1
        elif u in pos and v in pos:
            z=abs(pos[u]-pos[v])
            d=(ell-z if z%2 else z)//2
            a,b=max(1,d-s),min(5,d)
        else: a,b=1,5
        lo.append(a); hi.append(b)
    rad=[b-a+1 for a,b in zip(lo,hi)]; vol=prod(rad)
    one=(1<<vol)-1; step=[]; L=[]; unit=1
    for r in rad:
        step.append(unit)
        L.append([repeat(((1<<unit)-1)<<(unit*j),unit*r,vol//(unit*r)) for j in range(r)] if r>1 else [one])
        unit*=r
    @lru_cache(None)
    def le(J,b):
        if b<0: return 0
        if b>=sum(rad[abs(x)-1]-1 for x in J): return one
        x=J[-1]; i=abs(x)-1; r=rad[i]
        val=0
        for j in range(r):
            term=le(J[:-1],b-(j if x>0 else r-1-j))
            val |= L[i][j]&term
        return val
    eligible=one; compiled=[]
    for plus,minus,h in rows:
        base=sum(lo[i] for i in plus)-sum(hi[i] for i in minus)
        J=tuple([i+1 for i in plus if rad[i]>1]+[-i-1 for i in minus if rad[i]>1])
        cap=sum(rad[abs(x)-1]-1 for x in J)
        b=11*h-base
        if cap>b: eligible &= le(J,b)
        compiled.append((J,9*h-base,cap))
    todo=eligible
    if todo:
        fixed5=[i for i in range(21) if lo[i]==5]
        for m in np.flatnonzero(cuts[:,fixed5].all(axis=1)):
            if not todo: break
            take=todo; d=cuts[m]
            for i in range(21):
                if hi[i]==5 and not d[i]:
                    take &= one^L[i][-1]
                    if not take: break
            if not take: continue
            for j in np.flatnonzero(cd[m]<2*hs):
                J,b,cap=compiled[j]; bound=b+int(cd[m,j])
                if cap>bound:
                    take &= le(J,bound)
                    if not take: break
            todo^=take
    irr=todo.bit_count(); integral=fractional=0
    while todo:
        a=(todo&-todo).bit_length()-1
        q=[lo[i]+(a//step[i])%rad[i] for i in range(21)]
        t,d=palette(q)
        if d==1: integral+=1
        else: fractional+=1
        take=todo
        for i in range(21):
            if rad[i]>1:
                ok=0
                for j in range(rad[i]):
                    if t[i]<=(lo[i]+j)*d<=t[i]+d: ok |= L[i][j]
                take &= ok
        assert (take>>a)&1
        todo^=take
    le.cache_clear()
    return eligible.bit_count(),irr,integral,fractional,vol

start=time.monotonic()
for n,f in [(8,5),(9,3),(9,1)]:
    seen=set(); faces=[]
    for C in sorted(c for c in cycles if len(c)==n):
        es=edges(C)
        for P in combinations(es,f):
            N=tuple(i for i in es if i not in P)
            key=tuple(sorted(P)),tuple(sorted(N))
            if key in seen: continue
            orb={(tuple(sorted(h[i] for i in P)),tuple(sorted(h[i] for i in N))) for h in autos}
            seen.update(orb); faces.append((C,es,P,len(orb)))
    stats=Counter()
    for C,es,P,w in faces:
        if time.monotonic()-start>232: break
        a,b,c,d,vol=runface(C,es,P)
        stats.update(orbits=1,labeled_faces=w,eligible_pairs=w*a,irreducible_pairs=w*b,
                     irreducible_on_reps=b,integral_witnesses=c,fractional_witnesses=d)
        stats['max_box']=max(stats['max_box'],vol)
        stats['max_irr']=max(stats['max_irr'],b)
        if stats['orbits']%200==0: print((n,f),dict(stats),flush=True)
    print("RESULT",n,f,"of",len(faces),"orbits:",dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)
    if stats['orbits']<len(faces): break
```
