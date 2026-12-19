```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from time import monotonic
import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 275
def edge(u,v): return (min(u,v),max(u,v))

# Check the seam shortcut exactly. An excursion shorter than the rim arc
# of its own parity would form an odd walk of length <7 with the other arc.
for d in range(7):
    for l in range(1,7):
        a,b = sorted((d,7-d),key=lambda x:(x-l)%2)
        assert a%2==l%2 and (l>=a or (l+b<7 and (l+b)%2==1))
print("A crossing odd walk of length <7 cannot arise between eligible disks.",flush=True)

# Generate every connected five-hub plane core with distinguished outer face.
# Keep maximal cores for each outer contour; interior edges will be OPTIONAL.
def words(c):
    return {t[i:]+t[:i] for t in (c,c[::-1]) for i in range(len(t))}

def forms(H,c):
    out=defaultdict(set)
    for t in words(c):
        used=tuple(dict.fromkeys(t))
        for tail in permutations(set(range(5))-set(used)):
            ix={v:i for i,v in enumerate(used+tail)}
            w=tuple(ix[v] for v in t)
            out[w].add(frozenset(edge(ix[u],ix[v]) for u,v in H))
    w=min(out)
    return w,out[w]

byword=defaultdict(set)
for g in nx.graph_atlas_g():
    if len(g)!=5 or not nx.is_connected(g) or not nx.check_planarity(g)[0]: continue
    H=frozenset(edge(u,v) for u,v in g.edges)
    orders=[]
    for u in range(5):
        a=sorted(g[u])
        orders.append([(a[0],)+p for p in permutations(a[1:])])
    cs=set()
    for rot in product(*orders):
        nxt={(u,v):(v,rot[v][(rot[v].index(u)+1)%len(rot[v])])
             for u in range(5) for v in g[u]}
        seen=set(); faces=[]
        for dart in nxt:
            if dart in seen: continue
            t=dart; face=[]
            while t not in seen:
                seen.add(t); face.append(t[0]); t=nxt[t]
            faces.append(tuple(face))
        if len(faces)==len(H)-5+2:
            cs.update(min(words(f)) for f in faces)
    for c in cs:
        w,hs=forms(H,c)
        byword[w].update(hs)

templates=[]
for c,hs in byword.items():
    maximal={h for h in hs if not any(h<k for k in hs)}
    while maximal:
        h=min(maximal,key=lambda e:tuple(sorted(e)))
        _,orb=forms(h,c)
        maximal-=orb
        templates.append((h,c))
templates.sort(key=lambda t:(len(t[1]),-len(t[0]),t[1],sorted(t[0])))
print("Five-hub maximal core/contour classes by contour length:",
      sorted(Counter(len(c) for _,c in templates).items()),flush=True)

P=[sum(1<<j for j in c) for c in combinations(range(5),2)]
law=(5,41,42,82,84)
fixed=[sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7)]
def rotations(H,c):
    autos=[p for p in permutations(range(5))
           if {edge(p[u],p[v]) for u,v in H}==H]
    return sorted({min(tuple(p[i] for i in t) for p in autos) for t in words(c)})

def test(H,c,qs):
    pool=IDPool()
    v=pool.id
    cnf=[]
    add=cnf.append
    n=12
    R={edge(i,(i+1)%7) for i in range(7)}
    E={edge(u+7,w+7) for u,w in H}|{(i,u) for i in range(7) for u in range(7,12)}
    def walk(a,b,l): return v(('walk',edge(a,b),l))
    def path(e,l): return walk(*e,1) if l==1 else v(('path',e,l))
    fail={}; present={}
    for e in E:
        a,b,d=[path(e,l) for l in (1,2,3)]
        for x,y in combinations((a,b,d),2): add([-x,-y])
        for x,l in ((b,2),(d,3)): add([-x,walk(*e,l)])
        p=present[e]=v(('present',e))
        for x in (a,b,d): add([-x,p])
        add([-p,a,b,d])
        f=v(('same',e)); add([-f,a,d]); add([-a,f]); add([-d,f])
        fail[e,0]=b; fail[e,1]=a; fail[e,2]=f
    for a,b in combinations(range(n),2):
        add([-walk(a,b,1),walk(a,b,3)])
        add([-walk(a,b,2),-walk(a,b,3)])
        if b<7:
            for l in (1,2,3):
                ok=any((2*j-l)%7==(b-a)%7 for j in range(l+1))
                add([walk(a,b,l) if ok else -walk(a,b,l)])
        elif (a,b) not in E: add([-walk(a,b,1)])
        for k in range(n):
            if k not in (a,b):
                for i,j in ((1,1),(1,2),(2,1)):
                    add([-walk(a,k,i),-walk(k,b,j),walk(a,b,i+j)])

    # Exact existential coloring DP, encoded in its blocking direction.
    # A conditional state may be declared blocked only when EVERY choice
    # for the eliminated hub fails a spoke, a core edge, or a child state.
    factors=[]
    for u in range(5):
        tab={}
        for a in range(10):
            z=tab[a,]=v(('unary',u,a))
            add([-z]+[fail[(i,7+u),(fixed[i]&P[a]).bit_count()] for i in range(7)])
        factors.append(((u,),tab))
    for u,w in H:
        factors.append(((u,w),{(a,b):fail[(7+u,7+w),(P[a]&P[b]).bit_count()]
                               for a,b in product(range(10),repeat=2)}))
    while any(vs for vs,_ in factors):
        def scope(u): return set().union(*(set(vs) for vs,_ in factors if u in vs))
        u=min(set().union(*(set(vs) for vs,_ in factors)),key=lambda u:(len(scope(u)),u))
        rest=tuple(sorted(scope(u)-{u}))
        order=rest+(u,)
        group=[(tuple(order.index(j) for j in vs),tab) for vs,tab in factors if u in vs]
        factors=[(vs,tab) for vs,tab in factors if u not in vs]
        table={}
        for r in product(range(10),repeat=len(rest)):
            z=table[r]=v(('state',u,r))
            for a in range(10):
                w=r+(a,)
                add([-z]+[tab[tuple(w[i] for i in inds)] for inds,tab in group])
        factors.append((rest,table))
    assert len(factors)==1
    add([factors[0][1][()]])

    # A collar is a cyclic interleaving of seven rim-edge advances and m
    # contour advances. Anchor rim edge (6,0); q selects its contour corner.
    m=len(c)
    def z(i,t): return v(('step',i,t))
    for i in range(7):
        for t in range(1,m+1):
            if i==6: add([z(i,t)])
            if i: add([-z(i-1,t),z(i,t)])
            if t>1: add([-z(i,t),z(i,t-1)])
    avail={}
    for i in range(7):
        for t in range(m+1):
            y=avail[i,t]=v(('corner',i,t))
            if t: add([-y,z(i,t)])
            if i and t<m: add([-y,-z(i-1,t+1)])
    tags=[]
    for q in qs:
        tag=v(('use',q)); tags.append(tag)
        for i in range(7):
            for u in range(5):
                add([-tag,-present[i,7+u]]+[avail[i,t] for t in range(m+1) if q[t%m]==u])

    result=[]
    with Minisat22(bootstrap_with=cnf) as sat:
        for q,tag in zip(qs,tags):
            stop=min(deadline,monotonic()+7)
            ans=None
            while monotonic()<stop:
                sat.conf_budget(2000)
                ans=sat.solve_limited(assumptions=[tag])
                if ans is not None: break
            if ans:
                model=set(sat.get_model())
                paths=sorted((u,w,l) for u,w in E for l in (1,2,3) if path((u,w),l) in model)
                g=nx.cycle_graph(7)
                for u,w,l in paths:
                    nx.add_path(g,[u]+[(u,w,j) for j in range(1,l)]+[w])
                B=nx.Graph()
                for u,w in g.edges:
                    for p in (0,1): B.add_edge((u,p),(w,1-p))
                assert min(nx.shortest_path_length(B,(i,0),(i,1)) for i in range(7))==7
                for i in range(7): g.add_edge('exterior',i)
                assert nx.check_planarity(g)[0]
                for a in product(P,repeat=5):
                    x=fixed+list(a)
                    assert any((bool(x[u]&x[w]) if l==1 else not(x[u]&x[w]) if l==2
                                else x[u]==x[w]) for u,w,l in paths)
                print("Verified blocked integral law A (not fractional infeasibility):",paths,flush=True)
                result.append("blocked")
            else: result.append("unfinished" if ans is None else "all extend")
    return result

total=Counter()
for i,(H,c) in enumerate(templates):
    if monotonic()>=deadline: break
    qs=rotations(H,c)
    counts=Counter(test(H,c,qs)); total.update(counts)
    print(i,sorted(H),c,"anchored contour counts",dict(counts),
          "elapsed",round(monotonic()-start,1),flush=True)
print("Law A totals",dict(total),"of",sum(len(rotations(H,c)) for H,c in templates),
      "anchored core/contour classes",flush=True)
```
