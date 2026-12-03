```python
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict
from time import monotonic
from pysat.solvers import Minisat22

# A uniform coloring table can certify many sector words at once. Failure to
# find such a table is NOT an uncolorable word. No files from earlier runs used.
H,A,B,C,D,X,Y = range(7)
def edge(a,b):
    return tuple(sorted((a,b)))
def cycle(p):
    return {edge(p[i-1],p[i]) for i in range(len(p))}
def triang(p):
    if len(p)<=3: return [frozenset()]
    ans=set()
    for i in range(1,len(p)-1):
        for u in triang(p[:i+1]):
            for v in triang(p[i:]):
                ans.add(frozenset((u|v|{edge(p[0],p[i]),edge(p[i],p[-1])})-cycle(p)))
    return sorted(ans,key=lambda s:sorted(s))
E={}; N={}; split={}
def put(t,e,s=None):
    E[t]=e; split[t]=s
    N[t]={v:{b if a==v else a for a,b in e if v in (a,b)}
          for v in set().union(*map(set,e))}
    return t
core=cycle((H,A,C))
I=[put('G',core),put('TL',core|cycle((A,C,B))),put('TR',core|cycle((A,C,D))),
   put('E',core|cycle((A,C,X)))]
q=(A,C,D,B)
Q=[put(f'Q{i}{ear}',core|cycle(q)|di|(cycle((B,D,Y)) if ear else set()))
   for i,di in enumerate(triang(q)+[frozenset(edge(v,X) for v in q)])
   for ear in (0,1)]
I+=Q[::2]
q=(A,C,D,X,B)
P=[put(f'P{i}',core|cycle(q)|di) for i,di in enumerate(triang(q))]
S=[]
for l,r in product(range(2),repeat=2):
    q=(H,)+((B,) if l else ())+(A,C)+((D,) if r else ())
    for i,di in enumerate(triang(q)):
        S.append(put(f'S{l}{r}{i}',cycle(q)|di,(l,r)))
@lru_cache(None)
def legal(u,v):
    if split[u] is None: return split[v] is None
    return (split[u][1]==split[v][0] and
            not (split[u][1] and edge(H,C) in E[u] and edge(H,A) in E[v]))

def sweep(alpha,lengths,deadline):
    # A bouquet of directed phase cycles, sharing only phase 0. Every sector
    # word can be placed on any phase walk of the same length.
    arcs=[]; blocks=[]; nxt=1
    for m in lengths:
        path=[0]+list(range(nxt,nxt+m-1))+[0]; nxt+=m-1
        blocks.append(tuple(range(len(arcs),len(arcs)+m)))
        arcs.extend(zip(path,path[1:]))
    sol=Minisat22()
    keys={}
    def var(key):
        if key not in keys:
            k=4*len(keys)+1
            keys[key]=k
            sol.add_clause([k+j for j in range(4)])
            for j,h in combinations(range(4),2): sol.add_clause([-k-j,-k-h])
        return keys[key]
    hub=var(('h',)); sol.add_clause([hub])
    V={}
    for i,(a,b) in enumerate(arcs):
        for t in alpha:
            l,r=split[t] or (0,0)
            for x in N[t]:
                if x==H: k=hub
                elif x in (A,B): k=var(('s',a,x,l))
                elif x in (C,D): k=var(('s',b,x-2,r))
                else: k=var(('p',i,t,x))
                V[i,t,x]=k
    constraints=set()
    def require(vs,k):
        vs=tuple(sorted(set(vs)))
        if k<=1 or (vs,k) in constraints: return
        constraints.add((vs,k))
        for keep in combinations(range(4),k-1):
            sol.add_clause([v+c for v in vs for c in range(4) if c not in keep])
    def local(i,t,x):
        return [V[i,t,v] for v in N[t].get(x,())]
    for i in range(len(arcs)):
        for t in alpha:
            for x in N[t]:
                if x>=5: require(local(i,t,x),min(3,len(N[t][x])))
    def degree(u,v,x):
        a,b=N[u].get(x+2,set()),N[v].get(x,set())
        return len(a)+len(b)-int(H in a and H in b)-int(5-x in a and 3-x in b)
    joins={}
    for i,(_,a) in enumerate(arcs):
        for j,(b,_) in enumerate(arcs):
            if a!=b: continue
            for u in alpha:
                for v in alpha:
                    if not legal(u,v): continue
                    ks=tuple(min(3,degree(u,v,x)) for x in (A,B))
                    joins[i,u,j,v]=ks
                    for x,k in zip((A,B),ks):
                        require(local(i,u,x+2)+local(j,v,x),k)
    def attempt():
        for it in range(100):
            if monotonic()>deadline: return 'TIME'
            sol.conf_budget(6000)
            ok=sol.solve_limited()
            if ok is None: return 'BUDGET'
            if not ok: return 'NO UNIFORM TABLE'
            model=set(sol.get_model())
            color={k:next(c for c in range(4) if k+c in model) for k in keys.values()}
            def mask(i,t,x):
                return sum({1<<color[k] for k in local(i,t,x)})
            row={}
            for i in range(len(arcs)):
                for t in alpha:
                    def side(x):
                        return tuple(color[V[i,t,z]] if (i,t,z) in V else -1
                                     for z in (x,x+1))+(mask(i,t,x),mask(i,t,x+1))
                    row[i,t]=(side(A),side(C),mask(i,t,H))
                    assert all(mask(i,t,x).bit_count()>=min(3,len(nb))
                               for x,nb in N[t].items() if x>=5)
            for (i,u,j,v),ks in joins.items():
                r,l=row[i,u][1],row[j,v][0]
                assert all((min(r[x],l[x])<0 or r[x]==l[x]) and
                           (r[x+2]|l[x+2]).bit_count()>=ks[x] for x in (0,1))
            # Adversarial hub-mask DP from empty, not initialized as satisfied.
            # Even allow unequal end types within each block: this also certifies
            # arbitrary concatenations, including where two different blocks meet.
            mins=[]; bad=False
            for block in blocks:
                dp={(None,0):()}
                for i in block:
                    nd={}
                    for (prev,h),w in dp.items():
                        for t in alpha:
                            if prev is None or legal(prev,t):
                                nd.setdefault((t,h|row[i,t][2]),w+(t,))
                    dp=nd
                mins.append(min(h.bit_count() for _,h in dp))
                for (_,h),w in dp.items():
                    if h.bit_count()<3:
                        require([k for i,t in zip(block,w) for k in local(i,t,H)],3)
                        bad=True
            if bad: continue
            # Explicit whole-seam cyclic closure on powers. The initial state is
            # a real last row, including its type, colors and both right masks.
            closures=[]
            for block in blocks:
                for p in (1,3):
                    if alpha==Q and len(block)*p%4==0: continue
                    last=block[-1]; hist=defaultdict(int)
                    for start in alpha:
                        sr=row[last,start][1]
                        dp={(start,sr,0):1}
                        for i in block*p:
                            nd=defaultdict(int)
                            for (u,r,h),cnt in dp.items():
                                for t in alpha:
                                    if not legal(u,t): continue
                                    l,rr,hh=row[i,t]
                                    ks=joins[last,u,i,t]
                                    assert all((min(r[x],l[x])<0 or r[x]==l[x]) and
                                               (r[x+2]|l[x+2]).bit_count()>=ks[x]
                                               for x in (0,1))
                                    nd[t,rr,h|hh]+=cnt
                            dp=nd; last=i
                        for (v,r,h),cnt in dp.items():
                            if (v,r)==(start,sr): hist[h.bit_count()]+=cnt
                    assert min(hist)>=3
                    closures.append((len(block)*p,dict(sorted(hist.items()))))
            # Compact positive certificate. Seam strings are phase-ordered ('.'
            # means absent); private strings are arc-ordered in increasing x.
            seam={str((x,s)):''.join(str(color[keys['s',a,x,s]])
                         if ('s',a,x,s) in keys else '.' for a in range(nxt))
                  for x in (A,B) for s in (0,1)
                  if any(('s',a,x,s) in keys for a in range(nxt))}
            private={t:''.join(str(color[V[i,t,x]]) for i in range(len(arcs))
                              for x in sorted(N[t]) if x>=5)
                     for t in alpha if max(N[t])>=5}
            return ('CERTIFIED',mins,closures,seam,private)
        return 'ITERATION LIMIT'
    try: return attempt()
    finally: sol.delete()

for name,alpha in [('quad',Q),('pent',P),('spoke',S),('interrupted',I)]:
    end=monotonic()+62
    covered=set()
    for lengths in [(3,5),(5,6),(6,7),(7,9),(3,),(4,),(5,),(6,),(7,),(9,),(10,),(11,)]:
        if monotonic()>end: break
        if name=='quad' and any(m%4==0 for m in lengths): continue
        if all(m in covered for m in lengths): continue
        ans=sweep(alpha,lengths,end)
        print(name,lengths,ans,flush=True)
        if isinstance(ans,tuple):
            reachable={0}
            for n in range(1,151):
                if any(n-m in reachable for m in lengths): reachable.add(n)
            covered.update(reachable)
```
