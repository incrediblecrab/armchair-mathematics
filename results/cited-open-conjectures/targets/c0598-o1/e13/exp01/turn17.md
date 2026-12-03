```python
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.solvers import Cadical195

multi = tuple(s for s in range(1,16) if s.bit_count()>1)
cases = [(False,0,False),(False,0,True),(False,3,True),
         (True,0,True),(True,1,True),(True,3,True)]

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z^=a

def sq(d,i,j):
    return i!=j and (bool((i-j)%2) or bool(d & (1 if i%2==0 else 2)))

def instances(order,rain,d,full):
    masks=tuple(range(1,16 if full else 15))
    extra=order-4-len(masks)
    if extra<0: return
    autos=[]
    for p in permutations(range(4)):
        if all(sq(d,i,j)==sq(d,p[i],p[j]) for i,j in combinations(range(4),2)):
            autos.append(tuple(sum(1<<p[i] for i in bits(m)) for m in range(16)))
    for rep in combinations_with_replacement(masks,extra):
        f=Counter(rep)
        if not rain and sum(not f[1<<i] for i in range(4))>1: continue
        if any(f[1<<i]+f[1<<j]+f[(1<<i)|(1<<j)]<1 for i,j in combinations(range(4),2)): continue
        if any(tuple(sorted(a[m] for m in rep))<rep for a in autos): continue
        yield tuple(sorted(masks+rep))

def oriented_paths(A,k,limit=None):
    def go(v,P,ban):
        if len(P)==k:
            yield P
        else:
            for u in bits(A[v]&~ban):
                yield from go(u,P+(u,),ban|A[v]|(1<<u))
    count=0
    for v in range(len(A)):
        for P in go(v,(v,),1<<v):
            yield P
            count+=1
            if count==limit: return

def actual(A):
    n=len(A); U=(1<<n)-1; h=[z|1<<i for i,z in enumerate(A)]
    C=list(combinations_with_replacement(range(n),3)); idx={c:i for i,c in enumerate(C)}
    W=[U&~(h[i]|h[j]|h[k]) for i,j,k in C]
    sizes=[]; cache={}
    while True:
        sizes.append(sum(w.bit_count() for w in W))
        if not all(W): return False,sizes,0
        D={w:0 for w in set(W)}
        for w in D:
            u=0
            for v in bits(w): u|=h[v]
            D[w]=u
        WD=[D[w] for w in W]; new=[]
        for c,(i,j,k) in enumerate(C):
            if c not in cache:
                cache[c]=sorted({idx[tuple(sorted((p,q,r)))] for p in bits(h[i])
                                 for q in bits(h[j]) for r in bits(h[k])})
            z=W[c]
            for t in cache[c]:
                z&=WD[t]
                if not z: break
            new.append(z)
        if new==W: return True,sizes,min(w.bit_count() for w in W)
        W=new

def run(rain,d,cls,deadline):
    n=4+len(cls); verts=range(n); mask=(0,)*4+cls; U=(1<<n)-1
    stats=Counter()
    with Cadical195() as S:
        nv=1; TRUE=1; S.add_clause([TRUE])
        def var():
            nonlocal nv
            nv+=1
            return nv
        adj=[[0]*n for _ in verts]
        for j in verts:
            adj[j][j]=-TRUE
            for i in range(j):
                z=(TRUE if sq(d,i,j) else -TRUE) if j<4 else (
                  (TRUE if mask[j]>>i&1 else -TRUE) if i<4 else var())
                adj[i][j]=adj[j][i]=z
        seen=set()
        def add(cl):
            z=frozenset(cl)
            if TRUE in z: return
            z=z-{-TRUE}
            if z in seen or any(-x in z for x in z): return
            seen.add(z); S.add_clause(sorted(z))
        cells={m:[j for j in range(4,n) if mask[j]==m] for m in set(cls)}
        first=[cells[1<<i][0] for i in range(4)]
        if rain:
            for i,j in combinations(first,2): add([adj[i][j]])
        # At exactly four residual vertices their graph must be C4:
        # otherwise it is chordal and one mobile cop wins there.
        for i,j in combinations(range(4),2):
            free=[u for u in range(4,n) if mask[u]&~((1<<i)|(1<<j))==0]
            if len(free)==4:
                for v in free:
                    es=[adj[v][u] for u in free if u!=v]
                    for x,y in combinations(es,2): add([x,y])
                    add([-x for x in es])
        # Restricted cops have two distinct continuously marked square
        # vertices. They may change WHICH two are occupied in one move.
        C=[c for c in combinations(verts,3) if c[1]<4]
        ix={c:k for k,c in enumerate(C)}
        OM=[ix[tuple(j for j in range(4) if j!=i)] for i in range(4)]
        states=[]
        for c in C:
            m={}
            for r in verts:
                if r in c or any(adj[v][r]==TRUE for v in c): continue
                x=m[r]=var()
                for v in c: add([-x,-adj[v][r]])
            add(m.values());states.append(m)
        if rain:
            for i in range(4): add([states[OM[i]][first[i]]])
        else:
            from itertools import product
            for p in product(*(cells[1<<i] for i in range(4))):
                add([-states[OM[i]][v] for i,v in enumerate(p)]+
                    [-adj[u][v] for u,v in combinations(p,2)])
        def step(c,e):
            for q in permutations(e):
                free=[]
                for u,v in zip(c,q):
                    if u==v: continue
                    a=adj[u][v]
                    if a==-TRUE: break
                    if a!=TRUE: free.append(a)
                else:
                    if not free:return TRUE
                    assert len(free)==1
                    edge=free[0]
                    # Check the other matchings before returning a literal.
                    break
            else: return -TRUE
            for q in permutations(e):
                if all(u==v or adj[u][v]==TRUE for u,v in zip(c,q)): return TRUE
            return edge
        M=[[] for _ in C]
        for c,e in combinations(range(len(C)),2):
            edge=step(C[c],C[e])
            if edge!=-TRUE:
                M[c].append((e,edge)); M[e].append((c,edge))
        aux={}
        def reply(d,r):
            if (d,r) not in aux:
                y=aux[d,r]=var(); opts=[]
                for u,x in states[d].items():
                    a=TRUE if u==r else adj[u][r]
                    if a==-TRUE: continue
                    if a==TRUE: opts.append(x)
                    else:
                        b=var(); add([-b,a]); add([-b,x]); opts.append(b)
                add([-y]+opts)
            return aux[d,r]
        domseen=set(); moves=set()
        while monotonic()<deadline:
            S.conf_budget(18000)
            res=S.solve_limited()
            if res is False: return "excluded",stats
            if res is None: return "conflict-cap",stats
            model={v for v in S.get_model() if v>0}
            A=[sum(1<<j for j in verts if adj[i][j] in model) for i in verts]
            h=[a|1<<i for i,a in enumerate(A)]
            count=0
            for P in oriented_paths(A,6,180):
                add([-adj[u][v] if j==i+1 else adj[u][v] for i,u in enumerate(P)
                     for j,v in enumerate(P) if j>i]);count+=1
            stats["models"]+=1; stats["path cuts visited"]+=count
            dominated=0
            for c in combinations(verts,3):
                if c in domseen or h[c[0]]|h[c[1]]|h[c[2]]!=U: continue
                # Require a genuine safe start for this initial placement.
                domseen.add(c); opts=[]
                for v in verts:
                    if v in c or any(adj[u][v]==TRUE for u in c): continue
                    x=var();opts.append(x)
                    for u in c: add([-x,-adj[u][v]])
                add(opts);dominated+=1
                if dominated==25: break
            stats["domination triples"]+=dominated
            active=[sum(1<<r for r,x in m.items() if x in model) for m in states]
            cuts=0
            for c,m in enumerate(states):
                for r in bits(active[c]):
                    for e,a in M[c]:
                        if a not in model or active[e]&h[r]:continue
                        key=c,r,e
                        assert key not in moves
                        moves.add(key)
                        add([-m[r],-a,reply(e,r)]); cuts+=1
                        if cuts>=320:break
                    if cuts>=320: break
                if cuts>=320: break
            stats["cop move cuts"]+=cuts
            if count or cuts or dominated: continue
            win,hist,mn=actual(A)
            if win:
                counts=[sum(1 for _ in oriented_paths(A,k)) for k in range(1,7)]
                rows=tuple(a&((1<<i)-1) for i,a in enumerate(A))
                print("COUNTEREXAMPLE rows",rows,"oriented paths",counts,
                      "three-cop rounds",hist,"min fixed fiber",mn,flush=True)
                return "candidate",stats
            # This exact graph loses. A failed restricted search never
            # closes a different graph: block this labeled model only.
            stats["actual three-cop wins"]+=1
            add([-adj[i][j] if A[i]>>j&1 else adj[i][j]
                 for i,j in combinations(range(4,n),2)])
        return "time-cap",stats

end=monotonic()+240
totals=Counter()
for n in (21,22,23,24):
    jobs=[(rain,d,full,cls) for rain,d,full in cases for cls in instances(n,rain,d,full)]
    report=Counter(); work=Counter(); pending=[]
    for k,(rain,d,full,cls) in enumerate(jobs):
        if monotonic()>end:
            report["unvisited"]+=len(jobs)-k;break
        status,w=run(rain,d,cls,min(end,monotonic()+(15 if n==21 else 6 if n==22 else 2.5)))
        report[status]+=1; work+=w
        if status!="excluded":
            pending.append((rain,d,full,[(s,v) for s,v in Counter(cls).items() if v>1],status))
        if status=="candidate": break
    totals.update(report)
    print("order",n,"multiplicity orbits",len(jobs),"statuses",dict(report),
          "work",dict(work),"first unresolved",pending[:4],flush=True)
    if monotonic()>end or report["candidate"]: break
print("total",dict(totals))
```
