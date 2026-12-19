```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 275
def edge(u,v): return (min(u,v),max(u,v))
def words(c):
    return {t[i:]+t[:i] for t in (c,c[::-1]) for i in range(len(t))}

# Enumerate plane cores without an atlas. Triangulate bounded faces only.
# Removing an edge between the outer face and an inner triangle exposes
# a two-edge walk in place of that edge. Iterating leaves a plane tree.
# The inverse operation cuts a triangle from three consecutive corners.
def canonical(h,H,c):
    keys=[]
    for w in words(c):
        used=tuple(dict.fromkeys(w))
        for tail in permutations(set(range(h))-set(used)):
            ix={u:i for i,u in enumerate(used+tail)}
            keys.append((tuple(ix[u] for u in w),
                         tuple(sorted(edge(ix[u],ix[v]) for u,v in H))))
    return min(keys)

def catalog(h):
    trees={((0,1),((0,1),))}
    for n in range(2,h):
        trees={canonical(n+1,H+((u,n),),c[:i+1]+(n,u)+c[i+1:])
               for c,H in trees for i,u in enumerate(c)}
    out=set(trees); layer=trees
    while layer:
        nxt=set()
        for c,H in layer:
            if len(c)<=3: continue
            for w in (c[i:]+c[:i] for i in range(len(c))):
                a,b,d=w[:3]
                if a!=d and edge(a,d) not in H:
                    nxt.add(canonical(h,H+(edge(a,d),),(a,)+w[2:]))
        layer=nxt-out; out.update(layer)
    return sorted(out)

cats={h:catalog(h) for h in (5,6)}
for h,cs in cats.items():
    print(h,"hubs, triangulated bounded-face cores by outer contour length:",
          sorted(Counter(len(c) for c,H in cs).items()),flush=True)
assert len(cats[5])==14

A=(5,41,42,82,84); B=(9,37,42,82,84)
P=[sum(1<<j for j in c) for c in combinations(range(5),2)]
@lru_cache(None)
def anchors(h,H,c):
    autos=[p for p in permutations(range(h)) if
           {edge(p[a],p[b]) for a,b in H}==set(H)]
    return sorted({min(tuple(p[a] for a in w) for p in autos) for w in words(c)})

def survey(h,H,c,law,per_anchor):
    qs=anchors(h,H,c)
    if monotonic()>=deadline: return Counter(untried=len(qs))
    n=7+h
    fixed=[sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7)]
    S=sorted(set(c))
    E=sorted({(a+7,b+7) for a,b in H}|{(i,7+j) for i in range(7) for j in S})
    cnf=[]; add=cnf.append; v=IDPool().id
    def walk(a,b,l): return v(('walk',edge(a,b),l))
    def path(e,l): return walk(*e,1) if l==1 else v(('direct',e,l))
    present={}; bad={}
    for e in E:
        a,b,d=[path(e,l) for l in (1,2,3)]
        for x,y in combinations((a,b,d),2): add([-x,-y])
        add([-b,walk(*e,2)]); add([-d,walk(*e,3)])
        p=present[e]=v(('present',e))
        for x in (a,b,d): add([-x,p])
        add([-p,a,b,d])
        f=v(('eqbad',e)); add([-f,a,d]); add([-a,f]); add([-d,f])
        bad[e,0]=b; bad[e,1]=a; bad[e,2]=f
    for a,b in combinations(range(n),2):
        add([-walk(a,b,1),walk(a,b,3)])
        add([-walk(a,b,2),-walk(a,b,3)])
        if b<7:
            for l in (1,2,3):
                ok=any((2*j-l)%7==(b-a)%7 for j in range(l+1))
                add([walk(a,b,l) if ok else -walk(a,b,l)])
        elif (a,b) not in present: add([-walk(a,b,1)])
        for k in range(n):
            if k not in (a,b):
                for i,j in ((1,1),(1,2),(2,1)):
                    add([-walk(a,k,i),-walk(k,b,j),walk(a,b,i+j)])

    # A smallest obstruction cannot have an interior hub with <=2
    # restrictive neighbors: suppress its private path and use a smaller disk.
    # This is used only with all smaller hub counts proved for the given law.
    for u in range(7,n):
        ps=[p for e,p in present.items() if u in e]
        if len(ps)<3: add([])
        for x,y in combinations(ps,2): add([p for p in ps if p not in (x,y)])

    factors=[]
    for j in range(h):
        T={}
        for a in range(10):
            z=T[a,]=v(('badspokes',j,a))
            add([-z]+[bad[(i,7+j),(fixed[i]&P[a]).bit_count()]
                      for i in range(7) if (i,7+j) in present])
        factors.append(((j,),T))
    for j,k in H:
        factors.append(((j,k),{(a,b):bad[(7+j,7+k),(P[a]&P[b]).bit_count()]
                               for a,b in product(range(10),repeat=2)}))
    while any(V for V,_ in factors):
        active=set().union(*(set(V) for V,_ in factors))
        def scope(u): return set().union(*(set(V) for V,_ in factors if u in V))
        j=min(active,key=lambda u:(len(scope(u)),u))
        rest=tuple(sorted(scope(j)-{j})); order=rest+(j,)
        group=[(tuple(order.index(u) for u in V),T) for V,T in factors if j in V]
        factors=[(V,T) for V,T in factors if j not in V]
        T={}
        for r in product(range(10),repeat=len(rest)):
            z=T[r]=v(('blocked',j,r))
            for a in range(10):
                w=r+(a,)
                add([-z]+[t[tuple(w[i] for i in inds)] for inds,t in group])
        factors.append((rest,T))
    assert len(factors)==1
    add([factors[0][1][()]])

    # Seven consecutive, possibly zero-width intervals in the contour
    # parameter; each spoke has to lie inside the interval for its rim vertex.
    m=len(c)
    def step(i,t): return v(('step',i,t))
    for i,t in product(range(7),range(1,m+1)):
        if i==6: add([step(i,t)])
        if i: add([-step(i-1,t),step(i,t)])
        if t>1: add([-step(i,t),step(i,t-1)])
    avail={}
    for i,t in product(range(7),range(m+1)):
        y=avail[i,t]=v(('corner',i,t))
        if t: add([-y,step(i,t)])
        if i and t<m: add([-y,-step(i-1,t+1)])
    for q in qs:
        tag=v(('anchor',q))
        for i,j in product(range(7),S):
            add([-tag,-present[i,7+j]]+[avail[i,t] for t in range(m+1) if q[t%m]==j])

    counts=Counter()
    with Minisat22(bootstrap_with=cnf) as sat:
        for q in qs:
            end=min(deadline,monotonic()+per_anchor)
            ans=None
            while monotonic()<end:
                sat.conf_budget(1800)
                ans=sat.solve_limited(assumptions=[v(('anchor',q))])
                if ans is not None: break
            if ans is True:
                model=set(sat.get_model())
                paths=[(a,b,l) for a,b in E for l in (1,2,3) if path((a,b),l) in model]
                assert not any(all((not x[u]&x[w] if l==1 else
                                    bool(x[u]&x[w]) if l==2 else x[u]!=x[w])
                                   for u,w,l in paths) for ass in product(P,repeat=h)
                               for x in [fixed+list(ass)])
                print("Verified blocked integral law ONLY:",law,paths,flush=True)
                counts['blocked']+=1
            else:
                counts['all extend' if ans is False else 'unfinished']+=1
    return counts

# The three hard five-hub contours with no repeated exterior corner and
# perimeter 4 or 5 were finished for both laws in turn 8.
for h,law,limit in [(5,B,5),(6,A,2.2)]:
    work=[(c,H) for c,H in cats[h] if not
          (h==5 and len(set(c))==len(c) and len(c) in (4,5))]
    if h==6:
        work.sort(key=lambda t:(-len(t[0]),t))
    total=Counter()
    for c,H in work:
        if monotonic()>=deadline: break
        counts=survey(h,H,c,law,limit); total.update(counts)
        print(h,"B" if law==B else "A","contour",c,"core",H,
              dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
    print("Totals:",h,dict(total),"of",
          sum(len(anchors(h,H,c)) for c,H in work),"anchored cases",flush=True)
```
