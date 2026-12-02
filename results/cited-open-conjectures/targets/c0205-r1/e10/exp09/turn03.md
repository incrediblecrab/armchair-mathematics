```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from hashlib import sha256
import time

# In every strongly 3-connected completion, p must send into each sector:
# otherwise deletion of q and the tail of its incoming bridge cuts that sector off.
# Dually each sector sends into q. These use all three arcs in each direction.
# Local X must send to p (delete the two local matching heads); dually q sends
# to local Y. The one spare outgoing arc of q and incoming arc of p either
# coincide (q->p), or touch the same sector by its total degree balance.
# Thus at least two sectors are ordinary: exactly p->X, X->p, q->Y, Y->q.
# Compute an upper bound on the number of jointly critical internal heavy arcs
# in any ordinary sector, giving the exterior every benefit in the strong test
# and permitting it to be less helpful than reality in the criticality test.
P,Q=8,9
X=range(4); Y=range(4,8); V=range(10)
pairs=[(u,v) for u in X for v in X if u!=v]+[(u,v) for u in Y for v in Y if u!=v]
H=[(u,v) for u in Y for v in X]
pairs+=H+[(P,v) for v in X]+[(v,P) for v in X]+[(Q,v) for v in Y]+[(v,Q) for v in Y]+[(0,4),(1,5)]
S=[s for k in range(3) for s in combinations(V,k)]
def reach(E,s,u):
    left=set(V)-set(s); seen={u}
    while True:
        t=seen|{b for a,b in E if a in seen and b in left}
        if t==seen: return t
        seen=t
def local_case(en,ex):
    pool=IDPool()
    ed={e:pool.id(('e',e)) for e in pairs}
    hit={e:pool.id(('critical',e)) for e in H}
    cls=[]
    def exact(lits,n):
        if not 0<=n<=len(lits): cls.append([]);return
        for c in combinations(lits,n+1): cls.append([-a for a in c])
        for c in combinations(lits,len(lits)-n+1): cls.append(list(c))
    for u in V:
        od=3 if u in X else 4 if u in Y else 1
        ind=4 if u in X else 3 if u in Y else 1
        exact([a for (v,w),a in ed.items() if v==u],od-(u==ex))
        exact([a for (v,w),a in ed.items() if w==u],ind-(u==en))
    cls.extend([[ed[0,4]],[ed[1,5]]])
    first={(ex,P),(ex,Q)}
    last={(P,en),(Q,en)}
    full=first|last|{(P,Q),(Q,P),(ex,en)}
    # s outside this sector+gates: s=0 forces full exterior transfers;
    # s=1 leaves an intact first or last exterior sector; s=2 may erase all
    # exterior transfers in this relaxation. All transfers have private interiors.
    virtual=[full,first,last,set()]
    for e in H:
        cls.append([-hit[e],ed[e]])
        L=[pool.id((e,'L',v)) for v in V]
        R=[pool.id((e,'R',v)) for v in V]
        D=[pool.id((e,'S',v)) for v in V]
        for a,b,c in zip(L,R,D):
            cls.extend([[a,b,c],[-a,-b],[-a,-c],[-b,-c]])
        cls.extend([[-hit[e],L[e[0]]],[-hit[e],R[e[1]]]])
        for f,a in ed.items():
            if f!=e: cls.append([-hit[e],-a,-L[f[0]],-R[f[1]]])
        modes=[pool.id((e,'mode',k)) for k in range(4)]
        cls.append([-hit[e],*modes])
        for k,m in enumerate(modes):
            for d in combinations(D,(2,1,1,0)[k]+1):
                cls.append([-m,*[-v for v in d]])
            for u,v in virtual[k]: cls.append([-m,-L[u],-R[v]])
    # Enforce strong connectivity in the optimistic local graph after each S.
    # Enumerate distinct cut clauses once, discard supersets.
    cuts=set()
    for s in S:
        live=set(V)-set(s); vlist=sorted(live)
        for mask in range(1,(1<<len(live))-1):
            L={u for j,u in enumerate(vlist) if mask>>j&1}; R=live-L
            if any(u in L and v in R for u,v in full|{(0,4),(1,5)}): continue
            cuts.add(frozenset(a for (u,v),a in ed.items() if u in L and v in R))
    reduced=[]
    for c in sorted(cuts,key=lambda c:(len(c),tuple(sorted(c)))):
        if not any(d<=c for d in reduced): reduced.append(c)
    cls+=list(map(sorted,reduced))
    for k in range(5,-1,-1):
        sel=CardEnc.atleast(list(hit.values()),bound=k,vpool=pool,encoding=EncType.seqcounter).clauses if k else []
        with Solver(name='g4',bootstrap_with=cls+sel,with_proof=True) as so:
            t=time.monotonic(); ok=so.solve()
            if not ok:
                proof=so.get_proof() or []
                print('orbit',en,ex,'>=',k,'UNSAT','cuts',len(reduced),'proof lines',len(proof),
                      'digest',sha256('\n'.join(proof).encode()).hexdigest()[:20],
                      'sec',round(time.monotonic()-t,2),flush=True)
                continue
            pos={v for v in so.get_model() if v>0}
        E={e for e,a in ed.items() if a in pos}
        assert len(E&set(H))==5 and all(reach(E|full,s,min(set(V)-set(s)))==set(V)-set(s)
            and reach({(v,u) for u,v in E|full},s,min(set(V)-set(s)))==set(V)-set(s) for s in S)
        wit={}
        for e in E&set(H):
            for mode,F in enumerate(virtual):
                for s in S:
                    if len(s)>(2,1,1,0)[mode] or e[0] in s or e[1] in s: continue
                    if e[1] not in reach((E-{e})|F,s,e[0]):
                        wit[e]=(mode,s);break
                if e in wit: break
        assert len(wit)==k,(k,wit)
        print('orbit',en,ex,'relaxed maximum',k,'rows',
              [sum(1<<v for u,v in E if u==a) for a in V],
              'witnesses',sorted(wit.items()),flush=True)
        return k
print('ordinary sector local upper bounds; fixed matching 0->4,1->5; entry and exit orbit representatives',flush=True)
print('bounds',[local_case(en,ex) for en,ex in [(0,4),(0,5),(0,6),(2,4),(2,6)]])
```
