```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
N = 25
V = range(N)
E = list(combinations(V, 2))
T = list(combinations(V, 3))
walk = (0,7,1,6,2,5,3,4)

def card(s,p,xs,k,lower=False):
    if lower:
        xs,k = [-x for x in xs],len(xs)-k
    if k >= len(xs): return
    if k < 0: s.add_clause([]); return
    if k == 0:
        for x in xs: s.add_clause([-x])
        return
    s.append_formula(CardEnc.atmost(xs,k,vpool=p,encoding=EncType.seqcounter).clauses)

def graph_instance(t):
    p=IDPool()
    s=Solver(name="m22")
    add=s.add_clause
    R=[[0]*N for _ in V]
    O=[[0]*N for _ in V]
    for i,j in E:
        e=R[i][j]=R[j][i]=p.id()
        u=O[i][j]=p.id()
        v=O[j][i]=p.id()
        add([-u,-v]); add([-u,e]); add([-v,e]); add([-e,u,v])
    classes=[]
    groups=[]
    nxt=3
    for i,k in enumerate(t):
        common=list(range(nxt,nxt+6-k)); nxt+=6-k
        L=list(range(nxt,nxt+k)); nxt+=k
        H=list(range(nxt,nxt+k)); nxt+=k
        groups.extend((common,L,H))
        classes.extend((set(common+L+[i]),set(common+H+[i])))
    groups.append(list(range(nxt,N)))
    fr,fb=set(),set()
    for i in range(3):
        U=classes[2*((i+1)%3)]
        W=classes[2*((i+2)%3)+1]
        for j in V:
            if j==i: continue
            e=tuple(sorted((i,j)))
            if j in U: add([O[i][j]]); fr.add(e)
            elif j in W: add([O[j][i]]); fr.add(e)
            else: add([-R[i][j]]); fb.add(e)
    for C in classes:
        for i,j in combinations(sorted(C),2):
            fb.add((i,j)); add([-R[i][j]])
    assert not fr&fb
    for q in T:
        for i,j,k in permutations(q):
            add([-O[i][j],-O[j][k],-O[i][k]])
    for d in (0,1):
        for v in range(3,N):
            card(s,p,[O[v][u] if d==0 else O[u][v] for u in V if u!=v],7)
    for G in groups:
        for i,j in zip(G,G[1:]):
            equal=0
            for v in V:
                if v in (i,j): continue
                a,b=R[i][v],R[j][v]
                pre=[-equal] if equal else []
                add(pre+[-a,b])
                z=p.id()
                add(pre+[-a,-b,z]); add(pre+[a,b,z])
                equal=z

    # Six alternating outer deletions on ANY induced m-set give
    # e_blue <= (m-1)+...+(m-6), so e_red >= binom(m-6,2).
    # In particular the joins of two different size-seven classes
    # must contain >= binom(t+1,2) reds if their overlap is 7-t.
    tested=set()
    def density(Q):
        Q=tuple(sorted(Q))
        if Q in tested or len(Q)<8: return
        tested.add(Q)
        es=list(combinations(Q,2))
        req=comb(len(Q)-6,2)-sum(e in fr for e in es)
        if req>0:
            card(s,p,[R[i][j] for i,j in es if (i,j) not in fb|fr],req,True)
    # Large global lower bound is cheaper through the degree deficits.
    # A truncated red degree counter exposes the fourteen available
    # places; only eight of the 350 total places can be missing.
    missing=[]
    for v in range(3,N):
        known=sum(tuple(sorted((u,v))) in fr for u in V if u!=v)
        bits=[R[v][u] for u in V if u!=v and tuple(sorted((u,v))) not in fr|fb]
        old=[]
        for bit in bits:
            new=[p.id() for _ in range(min(14-known,len(old)+1))]
            for h,z in enumerate(new):
                a=old[h:h+1]
                b=old[h-1:h] if h else []
                if a: add([-a[0],z])
                add([-bit,z]+[-x for x in b])
                add([-z,bit]+a)
                if b: add([-z]+a+b)
            old=new
        missing.extend(-z for z in old)
        for _ in range(14-known-len(old)):
            z=p.id(); add([z]); missing.append(z)
    card(s,p,missing,8)
    for A,B in combinations(classes,2):
        density(A|B)
    for A in classes:
        for x in set(V)-A: density(A|{x})
    return s,R,density

def cliques(adj,k):
    out=[]
    def visit(pre,avail,need):
        while avail.bit_count()>=need:
            u=avail&-avail
            avail^=u
            v=u.bit_length()-1
            if need==1: out.append(pre+(v,))
            else: visit(pre+(v,),avail&~adj[v],need-1)
    visit((),(1<<len(adj))-1,k)
    return out

def lift(adj,seconds,anchor_order=None):
    # This solver sees only the UNDIRECTED graph, not the particular
    # orientation found in the unranked relaxation. Unless requested,
    # no anchor ordering is fixed and no order is rotated or reflected.
    n=len(adj)
    vv=range(n)
    pairs=list(combinations(vv,2))
    def red(i,j): return bool((adj[i]>>j)&1)
    Q=cliques(adj,7)
    if len(Q)>n-6:
        return "too many distinct blue K7",len(Q),0,None
    p=IDPool()
    s=Solver(name="m22")
    add=s.add_clause
    lt={}
    for i,j in pairs:
        lt[i,j]=p.id(); lt[j,i]=-lt[i,j]
    for i,j,k in combinations(vv,3):
        add([-lt[i,j],-lt[j,k],lt[i,k]])
        add([lt[i,j],lt[j,k],-lt[i,k]])
    if anchor_order is not None:
        for i,j in zip(anchor_order,anchor_order[1:]): add([lt[i,j]])

    # Twins have identical undirected rows off their own positions.
    # Renaming twins does not rotate or reflect any physical order.
    if anchor_order is None:
        for i,j in pairs:
            if not ((adj[i]^adj[j]) & ~((1<<i)|(1<<j))):
                add([lt[i,j]])

    # For either a blue or a red diagonal, all common red neighbours
    # must lie on one cyclic arc. Encode which arc via one common
    # sign for every such neighbour; all comparisons are linear lt.
    for i,j in pairs:
        C=[k for k in vv if red(i,k) and red(k,j)]
        if len(C)<2: continue
        d=p.id()
        for k in C:
            for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
                add([-lt[a,b],-lt[b,c],d])
                add([-lt[c,b],-lt[b,a],-d])

    # In an 8-set with exactly one red edge xy, avoidance requires
    # its two zero-based ranks to sum to 7 or 8. Equivalently, on the
    # six others, (# before x plus # before y) is 6 or 7.
    # These are precisely unions of two blue K7s intersecting in six.
    units=0
    for U,W in combinations(map(set,Q),2):
        C=U&W
        if len(C)!=6: continue
        x,=U-C
        y,=W-C
        if not red(x,y):
            s.delete()
            return "blue K8",len(Q),units,None
        bits=[lt[z,v] for z in C for v in (x,y)]
        card(s,p,bits,6,True); card(s,p,bits,7)
        units+=1

    # Exact AP8 constraint on vertex NAMES in an unknown order.
    # State (i,j) is the last edge of a standard traversal with i<j.
    # Extension alternates moving the left endpoint right and the
    # right endpoint left. No enumeration of successively bad orders.
    blue=[(i,j) for i in vv for j in vv if i!=j and not red(i,j)]
    old={(i,j):lt[i,j] for i,j in blue}
    for t in range(2,8):
        new={e:p.id() for e in blue} if t!=7 else {}
        for (i,j),q in old.items():
            for z in vv:
                if z==i or z==j: continue
                e=(z,j) if t%2==0 else (i,z)
                if red(*e): continue
                add([-q,-lt[i,z],-lt[z,j]]+([new[e]] if t!=7 else []))
        old=new
    deadline=monotonic()+seconds
    ans=None
    order=None
    while monotonic()<deadline and ans is None:
        s.conf_budget(3000)
        ans=s.solve_limited()
    if ans is True:
        yes={x for x in s.get_model() if x>0}
        def holds(x): return (abs(x) in yes)==(x>0)
        order=sorted(vv,key=lambda v:sum(holds(lt[x,v]) for x in vv if x!=v))
        r=[[red(x,y) for y in order] for x in order]
        rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a]
               for a,b,c,d in combinations(vv,4))
        bc=sum(not (r[a][h] or r[b][h] or r[b][g] or r[c][g] or
                    r[c][f] or r[d][f] or r[d][e])
               for a,b,c,d,e,f,g,h in combinations(vv,8))
        assert not rc and not bc
        if n==25:
            print("COUNTEREXAMPLE lex pairs bit 0 first",
                  hex(sum(1<<j for j,(a,b) in enumerate(pairs) if r[a][b])),
                  "MC4",rc,"/",comb(n,4),"standard AP8",bc,"/",comb(n,8),
                  "anchor ranks",tuple(order.index(x)+1 for x in range(3)),flush=True)
    s.delete()
    return str(ans),len(Q),units,order

control=[sum(1<<j for j in range(21) if j//7!=i//7) for i in range(21)]
assert lift(control,5)[0]=="True"
print("21-vertex positive order-control passed",flush=True)

# Work on the exact parameter in question. Prioritize profiles known
# to admit dense unranked graphs. Cover other labelled profiles next.
profiles=[(0,2,2),(4,0,0),(0,1,3),(2,2,0),(3,0,0),(0,4,0)]
profiles += [t for t in permutations(range(4),3) if sum(t)<=4 and t not in profiles]
profiles += [t for a in range(5) for b in range(5-a) for c in range(5-a-b)
             for t in [(a,b,c)] if t not in profiles]
assert len(profiles)==len(set(profiles))==35
stats=Counter()
graphs=[]
solvers=[]
found=False
for t in profiles:
    if monotonic()-start>148: break
    s,R,density=graph_instance(t)
    deadline=min(start+150,monotonic()+2.3)
    ans=None
    while monotonic()<deadline:
        s.conf_budget(2000)
        ans=s.solve_limited()
        if ans is False: break
        if ans is None: continue
        pos={x for x in s.get_model() if x>0}
        adj=[sum(1<<j for j in V if R[i][j] in pos) for i in V]
        bad=cliques(adj,8)
        if bad:
            for q in bad: density(q)
            ans=None
            continue
        assert sum(row.bit_count() for row in adj)>=342
        graphs.append((t,adj))
        break
    stats[str(ans)]+=1
    s.delete()
print("density-strengthened unranked branches",dict(stats),
      "not started",35-sum(stats.values()),"s",round(monotonic()-start,1),flush=True)

outcomes=Counter()
for ix,(t,adj) in enumerate(graphs):
    if monotonic()-start>261: break
    tm=max(1,(259-(monotonic()-start))/(len(graphs)-ix))
    ans,nq,nu,order=lift(adj,min(28,tm))
    outcomes[ans]+=1
    graphmask=sum(1<<i for i,(a,b) in enumerate(E) if adj[a]>>b&1)
    print("profile",t,"unranked mask",hex(graphmask),"edges",graphmask.bit_count(),
          "blue K7",nq,"one-red-edge 8-sets encoded",nu,"all-orders result",ans,
          "s",round(monotonic()-start,1),flush=True)
    if ans=="True":
        found=True
        break
print("order-lift census",dict(outcomes),"counterexample",found)
```
