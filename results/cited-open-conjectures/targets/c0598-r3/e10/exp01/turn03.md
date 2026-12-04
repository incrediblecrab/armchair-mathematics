```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# d=11: there are two outsiders beyond the eleven distinct private reps.
# Turn 1 excludes all-private holes. If one cross-pair hits both extras,
# parking it therefore wins. Otherwise the extras have nonempty disjoint
# masks on the same side. For a pair hitting exactly one extra, Turn 1
# excludes one-extra C5 and C6, so an induced one-extra C4 is necessary.
# Encode these C4s AND the actual moving-roamer kernel, then separate P6s.
def run(p,q,side,i,j,cap=9):
    d=p+q; n=24; O=range(d,n); S=range(p) if side==0 else range(p,d)
    u=S.start
    M=[1<<k for k in range(d)]+[((1<<i)-1)<<u,((1<<j)-1)<<(u+i)]
    pairs=[(a,b) for a in range(p) for b in range(p,d)]
    safe={(a,b):[r for r in O if not (M[r-d]&((1<<a)|(1<<b)))] for a,b in pairs}
    base=[(q if k<p else p)+sum(m>>k&1 for m in M) for k in range(d)]
    if max(base)>cap: return 'degree',0
    E={}; clauses=[]; nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    def edge(x,y): return E[min(x,y),max(x,y)]
    for x,y in combinations(range(n),2):
        v=var(); E[x,y]=v
        if x<p<=y<d: clauses.append([v])
        if x<d<=y: clauses.append([v if (M[y-d]>>x)&1 else -v])
    holes={}
    for e in (22,23):
        for x,y,z in permutations(range(d,22),3):
            if x>z: continue
            H=(e,x,y,z); req=set()
            for a0 in range(4):
                for dr in (-1,1):
                    t=[M[H[(a0+k*dr)%4]-d] for k in range(3)]
                    seen=t[0]|t[1]|t[2]
                    for c in range(d):
                        if not ((t[0]&~(t[1]|t[2]))>>c)&1: continue
                        opp=range(p,d) if c<p else range(p)
                        if all(seen>>s&1 for s in opp): continue
                        for s in (range(p) if c<p else range(p,d)):
                            if not (seen>>s)&1: req.add(tuple(sorted((s,c))))
            deg=base.copy()
            for a,b in req: deg[a]+=1; deg[b]+=1
            if max(deg)>cap: continue
            w=var(); holes[H]=w
            for a,b in req: clauses.append([-w,edge(a,b)])
            for a,b in combinations(range(4),2):
                v=edge(H[a],H[b])
                clauses.append([-w,v if (b-a)%2 else -v])
    for xy,rs in safe.items():
        if 22 in rs and 23 in rs: continue
        ws=[v for H,v in holes.items() if all(x in rs for x in H)]
        if not ws: return 'no C4',0
        clauses.append(ws)
    for x in range(n):
        card=CardEnc.atmost([edge(x,y) for y in range(n) if x!=y],bound=cap,
                           top_id=nv,encoding=EncType.seqcounter)
        nv=card.nv; clauses.extend(card.clauses)
    # K[h,r] safe cops-to-move state before accounting for current guard pair.
    # T[h,r] asserts every new guard pair leaves a legal reply from r into K[h].
    K={(h,r):var() for h in range(n) for r in O}
    T={(h,r):var() for h in range(n) for r in O}
    for h in range(n):
        clauses.append([K[h,r] for r in O])
        for r in O:
            clauses.append([-K[h,r]] if h==r else [-K[h,r],-edge(h,r)])
            ws={}
            for s in O:
                if s==r: ws[s]=K[h,s]
                else:
                    w=var(); ws[s]=w
                    clauses.extend(([-w,edge(r,s)],[-w,K[h,s]]))
            for rs in safe.values(): clauses.append([-T[h,r]]+[ws[s] for s in rs])
            for g in range(n):
                c=[-K[g,r],T[h,r]]
                if g!=h: c.append(-edge(g,h))
                clauses.append(c)
    visits=0
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        start=monotonic()
        while monotonic()-start<15:
            sol.conf_budget(3000)
            ok=sol.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',visits
            pos={v for v in sol.get_model() if v>0}
            adj=[0]*n
            for (x,y),v in E.items():
                if v in pos: adj[x]|=1<<y; adj[y]|=1<<x
            visits+=1
            added=0
            def walk(P,can):
                nonlocal added
                if len(P)==6:
                    if P[0]<P[-1]:
                        sol.add_clause([(-1 if b==a+1 else 1)*edge(P[a],P[b])
                                        for a,b in combinations(range(6),2)])
                        added+=1
                    return
                moves=can&adj[P[-1]]
                remain=can&~adj[P[-1]]
                while moves and added<250:
                    t=moves&-moves; moves-=t
                    walk(P+[t.bit_length()-1],remain)
            for x in range(n):
                walk([x],((1<<n)-1)^(1<<x))
                if added>=250: break
            if not added:
                print("RESTRICTED survivor only:",adj,flush=True)
                return 'SAT',visits
    return 'budget',visits

start=monotonic()
for p,q in ((3,8),(4,7),(5,6)):
    for side,s in enumerate((p,q)):
        tally=Counter()
        for i in range(1,s):
            for j in range(i,s-i+1):
                if monotonic()-start>267:
                    tally['not run']+=1
                    continue
                ans,models=run(p,q,side,i,j)
                tally[ans]+=1
                if ans not in ('degree','no C4'):
                    print((p,q,side,i,j),ans,models,flush=True)
        print((p,q,side),dict(tally),flush=True)
```
