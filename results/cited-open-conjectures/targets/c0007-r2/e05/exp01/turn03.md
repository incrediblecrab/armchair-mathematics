```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# Use template vertex names, not positions, so clique and degree propagation
# do not have to wait for an assignment of 25 position-to-type variables.
# Slot ordering: scan columns j in increasing order. A row is "seen" after
# its first hit F, and "dead" after it starts a completed AP4 b,e,c,d.
# At column j let S be the greatest previously seen blue neighbour.
# Each other previously seen neighbour becomes dead (K) if not already dead.
# A previously dead neighbour must be the column minimum (D), else AP6.
# New neighbours below S die immediately (FK); D may itself be S (DS).
# In every row the order is F, S*, K, D*. In every column: D, K*, S, F*.
# FK occupies the K group in its column; DS occupies the D group in its row.
# Max F,S,K,D slot counts are respectively 24,23,22,21. At 89 blue edges
# there is either one vacant slot OR one double tag, not both.

def templates():
    ans=[]
    maps=[[sum((1<<q[i]) for i in range(4) if m>>i&1) for m in range(16)]
          for q in permutations(range(4))]
    for sizes in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
        sing=tuple(1<<j for j in range(4) for _ in range(sizes[j]))
        orb=set()
        for h in combinations_with_replacement([m for m in range(1,16) if m.bit_count()>1],21-len(sing)):
            if all(sum(bool(m&(1<<i)) for m in h)==7-sizes[i] for i in range(4)):
                orb.add(min(tuple(sorted(z[m] for m in sing+h)) for z in maps))
        ans+=sorted(orb)
    return ans
T=templates()
V=range(25)
pairs=list(combinations(V,2))
tri=list(combinations(V,3))
five=list(combinations(V,5))

def run(t,e,seconds):
    start=monotonic()
    P=IDPool()
    C=[]
    def atmost(xs,k):
        if len(xs)>k: C.extend(CardEnc.atmost(xs,bound=k,vpool=P).clauses)
    def atleast(xs,k):
        if k>0: atmost([-x for x in xs],len(xs)-k)
    def one(xs):
        C.append(xs)
        for x,y in combinations(xs,2): C.append([-x,-y])
    def OR(xs):
        if len(xs)==1: return xs[0]
        v=P.id()
        C.append([-v]+xs)
        C.extend([[v,-x] for x in xs])
        return v
    def key(a,b): return (a,b) if a<b else (b,a)
    B={ab:P.id() for ab in pairs}
    L={ab:P.id() for ab in pairs}
    def lt(a,b): return L[a,b] if a<b else -L[b,a]
    for a,b,c in tri:
        C.extend([[-lt(a,b),-lt(b,c),lt(a,c)],[lt(a,b),lt(b,c),-lt(a,c)]])
    ms=(0,0,0,0)+T[t]
    facts={}
    for a,b in pairs:
        if a<4:
            facts[a,b]=bool(b>=4 and ms[b]>>a&1)
        elif ms[a]==ms[b] and ms[a].bit_count()==1: facts[a,b]=True
        if a>=4 and ms[a]==ms[b]: C.append([lt(a,b)])
    for ab,z in facts.items(): C.append([B[ab] if z else -B[ab]])
    # Symmetry of root names: keep only lexicographically minimal root order
    # among the images under permutations preserving the outsider multiset.
    aut=[q for q in permutations(range(4)) if
         sorted(sum(1<<q[i] for i in range(4) if m>>i&1) for m in T[t])==list(T[t])]
    for q in permutations(range(4)):
        if q!=min(tuple(h[x] for x in q) for h in aut):
            C.append([-lt(a,b) for a,b in zip(q,q[1:])])
    for q in five:
        ab=list(combinations(q,2))
        if not any(facts.get(i) is True for i in ab):
            C.append([B[i] for i in ab if i not in facts])

    # The degree deficits have known sum; use a small threshold DP per vertex.
    budget=425-2*e
    D=[]
    no=P.id(); C.append([-no])
    for a in range(4,25):
        inc=[key(a,b) for b in V if a!=b]
        xs=[B[ab] for ab in inc if ab not in facts]
        fixed=sum(facts.get(ab,False) for ab in inc)
        k=7-fixed
        prev=[-no]+[no]*(k+budget+1)
        for x in xs:
            nxt=[-no]
            for i in range(1,len(prev)):
                y=P.id()
                C.extend([[-prev[i],y],[-x,-prev[i-1],y],
                          [-y,prev[i],x],[-y,prev[i],prev[i-1]]])
                nxt.append(y)
            prev=nxt
        if k>=1:C.append([prev[k]])
        C.append([-prev[-1]])
        D+=prev[k+1:-1]
    atmost(D,budget)
    atleast(D,budget)
    for a,b in combinations(range(4),2):
        side=[v for v in V if v not in (a,b) and not facts[key(a,v)] and not facts[key(b,v)]]
        for x in side:
            atmost([-B[key(x,y)] for y in side if y!=x],5)

    # Six distinct symbols. At most one FK or DS is allowed and only at 211.
    symbols=('F','S','K','D','FK','DS') if e==211 else ('F','S','K','D')
    # Groups are monotone in neighbour order for each of the two ends of an
    # edge. A composite gets its own rank, equal to a normal group where
    # other edges can occur on either side of it.
    rowrank={'F':0,'S':1,'K':2,'D':3,'FK':2,'DS':3}
    colrank={'D':0,'K':1,'S':2,'F':3,'FK':1,'DS':0}
    row={a:[] for a in V}; col={a:[] for a in V}
    byslot={(a,h):[] for a in V for h in 'FSKD'}
    doubles={'FK':[],'DS':[]}
    for a,b in pairs:
        if facts.get((a,b)) is False: continue
        for i,j in [(a,b),(b,a)]:
            tags={s:P.id() for s in symbols}
            li=list(tags.values())
            C.append([-B[a,b],-lt(i,j)]+li)
            for x in li: C.extend([[-x,B[a,b]],[-x,lt(i,j)]])
            for x,y in combinations(li,2): C.append([-x,-y])
            for s,x in tags.items():
                for h in s: byslot[i if h in 'FK' else j,h].append(x)
                if len(s)==2: doubles[s].append(x)
            for rank,groups,vertex,other in [(rowrank,row,i,j),(colrank,col,j,i)]:
                # Threshold literals greatly reduce the number of ordering clauses.
                lo=[OR([x for s,x in tags.items() if rank[s]<=h]) for h in range(3)]
                hi=[OR([x for s,x in tags.items() if rank[s]>h]) for h in range(3)]
                groups[vertex].append((other,lo,hi))
    for groups in [row,col]:
        for group in groups.values():
            for a,lo,_ in group:
                for b,_,hi in group:
                    if b!=a:
                        C.extend([[-lo[h],-hi[h],lt(a,b)] for h in range(3)])
    # DS is the column's S, so no K/FK may occur before it (a dead hit has
    # to be minimum). If FK occurs then the row has no pure S before dying.
    # These conditions follow from DS consuming both extremal column slots
    # and FK consuming both row slots only together with the extra clauses.
    # Encode them by excluding *all* column K in a DS column and all row S
    # in an FK row; these exclusions are only for pure S, not later DS hits.
    # Decode via the tag metadata stored below rather than allocation order.
    # For FK, pure S would have to be before first use; for DS a pure K
    # would have to be before the greatest seen neighbour, which is minimum.
    # Install directly by recovering literals from the byslot collections.
    for a in V:
        if e==211:
            fk=set(byslot[a,'F'])&set(byslot[a,'K'])
            ds=set(byslot[a,'D'])&set(byslot[a,'S'])
            # row S targets are in the column S slots at its later neighbours.
            for j,lo,hi in row[a]:
                for z in fk: C.append([-z,-hi[0],-lo[1]])
            for i,lo,hi in col[a]:
                for z in ds: C.append([-z,-hi[0],-lo[1]])
    occ={}
    for k,xs in byslot.items():
        atmost(xs,1)
        occ[k]=OR(xs)
    # Identify first four and last three positions, to name every missing
    # chronological slot independently of which template label occupies it.
    endpoints={}
    for side in ['first','last']:
        previous=[]
        for r in range(4 if side=='first' else 3):
            xs=[P.id() for _ in V]; one(xs)
            for a in V:
                for b in V:
                    if a!=b:
                        C.append([-xs[a],lt(a,b) if side=='first' else lt(b,a)]
                                 +[z[b] for z in previous])
                for z in previous:C.append([-z[a],-xs[a]])
            previous.append(xs)
        endpoints[side]=previous
    missing={h:[] for h in 'FSKD'}
    for h,side,limit in [('F','last',1),('K','last',3),('S','first',2),('D','first',4)]:
        for a in V:
            exc=[x[a] for x in endpoints[side][:limit]]
            for z in exc:C.append([-z,-occ[a,h]])
            v=P.id()
            C.append([v,occ[a,h]]+exc)
            for z in [occ[a,h]]+exc:C.append([-v,-z])
            missing[h].append(v)
    branches={h:OR(z) for h,z in missing.items()}
    if e==211:
        for s,z in doubles.items(): branches[s]=OR(z)
        one(list(branches.values()))
        atmost(sum(missing.values(),[])+sum(doubles.values(),[]),1)
    else:
        for z in branches.values():C.append([-z])
        branches={'full':-no}

    print('built',t,e,P.top,len(C),'seconds',round(monotonic()-start,1),flush=True)
    with Glucose4(bootstrap_with=C) as sol:
        for h,z in branches.items():
            sol.conf_budget(18000 if e==211 else 45000)
            res=sol.solve_limited(assumptions=[z])
            print('branch',t,e,h,res,'conflicts',sol.accum_stats()['conflicts'],
                  'sec',round(monotonic()-start,1),flush=True)
            if res:
                M=set(sol.get_model())
                q=sorted(V,key=lambda a:sum(lt(b,a) in M for b in V if b!=a))
                blue={ab for ab in pairs if B[key(q[ab[0]],q[ab[1]])] in M}
                mask=sum(1<<i for i,ab in enumerate(pairs) if ab not in blue)
                K=sum(all(ab not in blue for ab in combinations(v,2)) for v in five)
                A=sum(all(ab in blue for ab in [(a,f),(b,f),(b,j),(c,j),(c,d)])
                      for a,b,c,d,j,f in combinations(V,6))
                print('CHECK',t,e,h,hex(mask),mask.bit_count(),K,A,flush=True)
                assert mask.bit_count()==e and K==A==0
                raise SystemExit
            if monotonic()-start>seconds:break
start=monotonic()
for e,ids in [(211,[7,11,15]),(210,[3,4,7,8,9,11,14,15])]:
    for t in ids:
        if monotonic()-start>255:break
        run(t,e,32 if e==211 else 13)
```
