```python
from itertools import combinations, permutations, product
from time import monotonic
from collections import Counter
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Finish the difficult five-hub contours with fixed collars instead of
# asking SAT to discover the collar. An UNSAT assumption core certifies
# every other collar omitting those same spokes.
start = monotonic()
deadline = start + 278
P = [sum(1 << j for j in c) for c in combinations(range(5), 2)]
laws = [(5,41,42,82,84), (9,37,42,82,84)]
def edge(a,b): return min(a,b),max(a,b)
def act(m,s,r):
    return sum(1 << ((s*i+r)%7) for i in range(7) if m>>i&1)

def collars(H,c,law):
    m=len(c)
    raw=set()
    for cuts in combinations(range(7+m-1),m-1):
        p=(-1,)+cuts+(7+m-1,)
        widths=[b-a-1 for a,b in zip(p,p[1:])]
        for r in range(7):
            a=r; mask=0
            for u,w in zip(c,widths):
                for i in range(w+1): mask |= 1<<(7*u+(a+i)%7)
                a+=w
            raw.add(mask)
    inv=[set() for _ in range(35)]
    maximal=[]
    for mask in sorted(raw,key=lambda t:(-t.bit_count(),t)):
        bits=[i for i in range(35) if mask>>i&1]
        if set.intersection(*(inv[i] for i in bits)): continue
        maximal.append(mask)
        for i in bits: inv[i].add(mask)
    syms=[(s,r) for s in (-1,1) for r in range(7)
          if tuple(sorted(act(a,s,r) for a in law))==law]
    autos=[p for p in permutations(range(5))
           if {edge(p[u],p[v]) for u,v in H}==H]
    cache={(a,s,r):act(a,s,r) for a in range(128) for s,r in syms}
    def canonical(mask):
        options=[]
        for s,r in syms:
            v=[cache[(mask>>(7*j))&127,s,r] for j in range(5)]
            options.extend(sum(v[j]<<(7*p[j]) for j in range(5)) for p in autos)
        return min(options)
    return len(raw),len(maximal),sorted(set(map(canonical,maximal)))

def run(H,c,law,limit):
    H=set(H); fixed=[sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7)]
    raw,mx,T=collars(H,c,law)
    pool=IDPool()
    var=pool.id
    clauses=[]
    add=clauses.append
    R={edge(i,(i+1)%7) for i in range(7)}
    E=sorted({(u+7,w+7) for u,w in H}|{(i,u+7) for i in range(7) for u in set(c)})
    def path(e,l): return var(('edge',e,l))
    present={}; fail={}
    for e in E:
        a,b,d=[path(e,l) for l in (1,2,3)]
        for x,y in combinations((a,b,d),2): add([-x,-y])
        p=present[e]=var(('present',e))
        for x in (a,b,d): add([-x,p])
        add([-p,a,b,d])
        f=var(('eqbad',e)); add([-f,a,d]); add([-a,f]); add([-d,f])
        fail[e,0]=b; fail[e,1]=a; fail[e,2]=f

    # A nonextending disk with <=5 hubs must actually use all five at
    # degree >=3: otherwise suppress/delete one and use the <=4-hub result.
    # Multiple private paths of restrictive lengths cannot have opposite
    # parity (their union would contain a 3- or 5-cycle).
    for u in range(7,12):
        inc=[p for e,p in present.items() if u in e]
        if len(inc)<3: add([])
        for a,b in combinations(inc,2): add([p for p in inc if p not in (a,b)])

    # Enumerate short cycles directly, with no auxiliary walk variables.
    adj=[set() for _ in range(12)]
    for u,w in R|set(E): adj[u].add(w); adj[w].add(u)
    pats={t:[p for p in product((1,2,3),repeat=t) if sum(p) in (3,5)]
          for t in (3,4,5)}
    def dfs(seq):
        t=len(seq); u=seq[-1]
        if t>=3 and seq[0] in adj[u] and seq[1]<u:
            es=[edge(seq[i-1],seq[i]) for i in range(t)]
            for p in pats[t]:
                if all(e not in R or l==1 for e,l in zip(es,p)):
                    add([-path(e,l) for e,l in zip(es,p) if e not in R])
        if t<5:
            for w in adj[u]:
                if w>seq[0] and w not in seq: dfs(seq+(w,))
    for u in range(12): dfs((u,))

    factors=[]
    for u in range(5):
        tab={}
        for a in range(10):
            z=tab[a,]=var(('badspokes',u,a))
            add([-z]+[fail[(i,7+u),(fixed[i]&P[a]).bit_count()]
                      for i in range(7) if (i,7+u) in present])
        factors.append(((u,),tab))
    for u,w in H:
        factors.append(((u,w),{(a,b):fail[(7+u,7+w),(P[a]&P[b]).bit_count()]
                                for a,b in product(range(10),repeat=2)}))
    while any(vs for vs,_ in factors):
        active=set().union(*(set(vs) for vs,_ in factors))
        def scope(u): return set().union(*(set(vs) for vs,_ in factors if u in vs))
        u=min(active,key=lambda j:(len(scope(j)),j))
        rest=tuple(sorted(scope(u)-{u})); order=rest+(u,)
        group=[(tuple(order.index(j) for j in vs),tab) for vs,tab in factors if u in vs]
        factors=[(vs,tab) for vs,tab in factors if u not in vs]
        table={}
        for r in product(range(10),repeat=len(rest)):
            z=table[r]=var(('blocked',u,r))
            for a in range(10):
                w=r+(a,)
                add([-z]+[tab[tuple(w[i] for i in inds)] for inds,tab in group])
        factors.append((rest,table))
    assert len(factors)==1
    add([factors[0][1][()]])

    spoke={7*j+i:present[i,7+j] for j in set(c) for i in range(7)}
    rev={-p:1<<i for i,p in spoke.items()}
    end=min(deadline,monotonic()+limit)
    cores=set(); done=skipped=0; unknown=[]
    with Minisat22(bootstrap_with=clauses) as sat:
        for t in T:
            if any(not t&cm for cm in cores):
                done+=1; skipped+=1; continue
            if monotonic()>=end: continue
            ass=[-p for i,p in spoke.items() if not (t>>i&1)]
            sat.conf_budget(3000)
            result=sat.solve_limited(assumptions=ass)
            if result is None: unknown.append((t,ass)); continue
            if result:
                model=set(sat.get_model())
                paths=[(u,w,l) for u,w in E for l in (1,2,3) if path((u,w),l) in model]
                assert not any(all((not x[u]&x[w] if l==1 else
                                    bool(x[u]&x[w]) if l==2 else x[u]!=x[w])
                                   for u,w,l in paths)
                               for a in product(P,repeat=5) for x in [fixed+list(a)])
                return raw,mx,len(T),done,("blocked integral law only",paths)
            core=sum(rev[a] for a in (sat.get_core() or []))
            assert not core&t
            cores.add(core); done+=1
        for t,ass in unknown:
            if any(not t&cm for cm in cores):
                done+=1; skipped+=1; continue
            while monotonic()<end:
                sat.conf_budget(4000)
                result=sat.solve_limited(assumptions=ass)
                if result is not None: break
            else: continue
            if result:
                model=set(sat.get_model())
                paths=[(u,w,l) for u,w in E for l in (1,2,3) if path((u,w),l) in model]
                return raw,mx,len(T),done,("possible blocked integral law; verify",paths)
            cores.add(sum(rev[a] for a in (sat.get_core() or []))); done+=1
    return raw,mx,len(T),done,("skipped by UNSAT core",skipped,"unresolved",len(T)-done)

cases=[
    ("pentagon fan",[(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4)],(0,1,2,3,4)),
    ("square wheel",[(0,1),(0,3),(0,4),(1,2),(1,4),(2,3),(2,4),(3,4)],(0,1,2,3)),
    ("square diagonal",[(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,3),(2,4)],(0,1,2,3))]
for name,H,c in cases:
    for label,law in zip("AB",laws):
        if monotonic()>=deadline: break
        t=monotonic()
        print(label,name,"raw / maximal / symmetry classes / certified / detail:",
              run(H,c,law,75 if name=="pentagon fan" else 30),
              "seconds",round(monotonic()-t,2),flush=True)
```
