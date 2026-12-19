```python
from itertools import combinations
from collections import Counter, deque
from fractions import Fraction
from time import monotonic
import numpy as np
import networkx as nx
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

faces=[[0,6,7,1,12,13,2,9,8],[3,4,16,5],[0,6,7,1,14,4,3,11,10],
       [0,8,9,2,15,5,3,11,10],[1,12,13,2,15,5,16,4,14]]
def edge(a,b): return (a,b) if a<b else (b,a)
V=set(range(16))
fullbase={edge(a,b) for f in faces for a,b in zip(f,f[1:]+f[:1])}
base={e for e in fullbase if 16 not in e}
P=[]; places={}
for fi,f in enumerate(faces):
    for a,b in combinations(range(len(f)),2):
        e=edge(f[a],f[b])
        if 16 not in e and e not in base:
            i=len(P)+1;P.append((fi,a,b,e));places.setdefault(e,[]).append(i)
pool=IDPool(start_from=len(P)+1)
X={e:pool.id(('edge',e)) for e in places}
geometry=[]
for i,(fi,a,b,e) in enumerate(P,1):
    for j,(fj,c,d,r) in enumerate(P[:i-1],1):
        if e==r or fi==fj and (a<c<b<d or c<a<d<b):geometry.append([-i,-j])
for e,x in X.items():
    geometry.append([-x,*places[e]])
    geometry.extend([x,-p] for p in places[e])

def finish(s,seconds):
    start=monotonic();U=sorted(V-set(s))
    cls=geometry+[[X[e]] for e in combinations(s,2) if e not in base]
    for T in combinations(U,4):
        E=list(combinations(T,2))
        if not any(e in base for e in E):
            cls.append([X[e] for e in E if e in X])
        if all(e in base or e in X for e in E):
            cls.append([-X[e] for e in E if e not in base])
    for v in U:
        fixed=sum(edge(u,v) in base for u in U if u!=v)
        opts=[X[edge(u,v)] for u in U if u!=v and edge(u,v) in X]
        if fixed<4:
            if fixed+len(opts)<4:cls.append([])
            else:cls.extend(CardEnc.atleast(opts,bound=4-fixed,vpool=pool,encoding=EncType.seqcounter).clauses)
    packs=0
    with Solver(name='cadical195',bootstrap_with=cls) as S:
        while monotonic()-start<seconds:
            S.conf_budget(30000);r=S.solve_limited()
            if r is None:continue
            if not r:
                print('outside K4',s,'exhausted; certified packs',packs,'seconds',round(monotonic()-start,2),flush=True)
                return True
            pos=set(v for v in S.get_model() if v>0)
            E={e for e in combinations(U,2) if e in base or X.get(e) in pos}
            ei={e:1<<i for i,e in enumerate(sorted(E))}
            tri=[(sum(ei[e] for e in combinations(t,2)),t) for t in combinations(U,3) if all(e in E for e in combinations(t,2))]
            def pack(j,once,twice,left):
                if not left:return ()
                for i in range(j,len(tri)-left+1):
                    m,t=tri[i]
                    if not m&twice:
                        ans=pack(i+1,once|m,twice|(m&once),left-1)
                        if ans is not None:return (t,)+ans
                return None
            ans=pack(0,0,0,12)
            if ans is None:
                print('unpacked',s,sorted(E),flush=True);return False
            load=Counter(e for t in ans for e in combinations(t,2))
            assert len(set(ans))==12 and max(load.values())<=2 and load.keys()<=E
            S.add_clause([-X[e] for e in load if e not in base]);packs+=1
    print('timeout',s,packs,flush=True)
    return False

# Verify the three cost upper witnesses independently on the expanded graphs.
examples=[
(6,[(0,6,12),(0,7,12),(0,9,13),(0,8,13),(2,4,6)],
 {(1,7):2,(6,12):2,(7,12):1,(9,13):3}),
(5,[(0,6,8),(0,7,8),(0,9,12),(0,9,13),(2,0,7),(2,1,4),(3,10,15),(4,12,14),(4,4,5)],
 {(0,6):2,(1,14):3,(3,5):2,(6,8):1,(7,8):2,(9,13):3,(0,7):1,(4,5):1}),
(4,[(0,6,12),(0,7,12),(0,9,13),(0,8,13),(2,0,14),(2,0,11),(2,1,6),(2,4,11),
    (3,0,15),(3,2,8),(3,10,15),(3,3,10),(4,14,15),(4,4,5),(4,5,14)],
 {(0,10):1,(1,7):3,(3,4):2,(3,11):1,(10,11):2,(6,12):3,(9,13):3,
  (0,15):2,(2,8):3,(14,15):1,(4,5):1,(5,14):2})]
def check_example(target,ch,q):
    placed=[(fi,*sorted((faces[fi].index(u),faces[fi].index(v))),edge(u,v)) for fi,u,v in ch]
    assert all(p in P for p in placed)
    assert not any(e==r or fi==fj and (a<c<b<d or c<a<d<b)
                   for (fi,a,b,e),(fj,c,d,r) in combinations(placed,2))
    E=base|{p[-1] for p in placed}; C=sum(q.values())
    assert q.keys()<=E
    def mask(e):return (1<<e[0])|(1<<e[1])
    direct=[mask(e) for e in E if e not in q]
    repaired=[mask(e) for e in q]
    ms=[s for s in range(1<<16) if all(s&m!=m for m in direct)]
    loss=[sum(m&s==m for m in repaired) for s in ms]
    a0=max(s.bit_count() for s,l in zip(ms,loss) if not l)
    A=max(s.bit_count()-l+C for s,l in zip(ms,loss))
    G=nx.Graph();paths={};w={i:int(i!=16) for i in range(17)};n=17
    for e in sorted(E|fullbase):
        u,v=e;t=3 if e==(4,16) else q.get(e,0)
        path=[u,*range(n,n+2*t),v];n+=2*t
        paths[e]=path;nx.add_path(G,path)
        for i in path[1:-1]:w[i]=min(w[u],w[v])
    W=sum(w.values())
    def paritydist(r):
        seen={(r,0)};D=deque([(r,0)])
        while D:
            u,l=D.popleft()
            if u==r and l&1:return l
            for v in G[u]:
                p=(v,1-(l&1))
                if p not in seen:seen.add(p);D.append((v,l+1))
        return 10**6
    og=min(paritydist(r) for r in G)
    assert nx.check_planarity(G)[0] and og>=9 and W==16+2*C and A==a0+C and target==a0
    print('verified A0,C,N,W,A,oddg,margin:',a0,C,n,W,A,og,3*W-7*A,flush=True)
    # Try a matching upper coloring. For an odd (1+2q)-edge path
    # endpoint intersection at most q*(a-2b) suffices.
    ratio=Fraction(W,A)
    for a,b in [(ratio.numerator,ratio.denominator),(7,3)]:
        tight=a*A==b*W
        masks=[s for s,l in zip(ms,loss) if not tight or s.bit_count()-l==a0]
        M=np.array([[1]*len(masks)]+[[int(s>>v&1) for s in masks] for v in range(16)]
                  +[[int(s&m==m) for s in masks] for m in repaired])
        ub=np.array([a]+[b]*16+[(a-2*b)*v for v in q.values()])
        lb=ub.copy() if tight else np.array([a]+[b]*16+[0]*len(q))
        res=milp(np.zeros(len(masks)),integrality=np.ones(len(masks)),
                 bounds=Bounds(0,np.full(len(masks),a)),
                 constraints=LinearConstraint(csr_matrix(M),lb,ub),
                 options={'time_limit':6})
        if res.x is None:continue
        z=np.rint(res.x).astype(int); y=M@z
        assert np.all(z>=0) and np.all(y>=lb) and np.all(y<=ub)
        word=[s for s,t in zip(masks,z) for _ in range(t)]
        pal=set(range(a))
        colors={i:{j for j,s in enumerate(word) if s>>i&1} for i in range(16)}
        colors[16]=set(sorted(pal-colors[5],key=lambda j:(j in colors[4],j))[:b])
        for (u,v),path in paths.items():
            current=colors[u];targetset=colors[v]
            for j in range(1,len(path)-1,2):
                bad=sorted(current&targetset)[:a-2*b]
                nxt=(current-set(bad))|set(sorted(pal-(current|targetset))[:len(bad)])
                colors[path[j]]=set(sorted(pal-(current|nxt))[:b]);colors[path[j+1]]=nxt
                current=nxt
        assert colors.keys()==set(G) and all(len(s)==b for s in colors.values())
        assert all(not colors[u]&colors[v] for u,v in G.edges())
        print('expanded coloring checked',a,b,'branch membership masks (bit i = vertex i)',
              ' '.join(f'{s:04x}' for s in word),flush=True)
        break
    else:print('no matching or (7:3) upper witness obtained',flush=True)

for ex in examples:check_example(*ex)
results=[finish(s,54) for s in [(3,4,5,11),(3,4,5,14),(3,4,10,11)]]
print('all outstanding order-12 orbits settled:',all(results),flush=True)
```
