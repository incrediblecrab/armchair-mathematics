```python
from itertools import combinations
from random import Random
from time import monotonic
from pysat.solvers import Solver

V = range(50)
F = (1 << 50) - 1
def tr(v,a,b):
    return 25*(v//25)+5*((v//5+a)%5)+(v+b)%5
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z
H=[0]*50
def add(g,u,v):
    g[u]|=1<<v
    g[v]|=1<<u
for x in range(5):
    for y in range(5):
        u=5*x+y
        add(H,u,tr(u,0,1))
        add(H,u+25,tr(u+25,0,2))
        for t in range(5):
            add(H,u,25+5*t+(y+(t-x)**2)%5)
ns=[list(bits(m)) for m in H]
I=range(7)
pairs=list(combinations(I,2))
trip=list(combinations(I,3))
quad=list(combinations(I,4))
match3=[(a,b,c) for a,b,c in combinations(pairs,3) if len(set(a+b+c))==6]

def search(ax,by):
    rng=Random(5197)
    t0=monotonic()
    E=[[0]*50 for _ in V]
    orb=[()]
    for u,v in combinations(V,2):
        if H[u]>>v&1 or E[u][v]:
            continue
        o=[(tr(u,ax*k,by*k),tr(v,ax*k,by*k)) for k in range(5)]
        for w,z in o:
            assert not E[w][z] and not (H[w]>>z&1)
            E[w][z]=E[z][w]=len(orb)
        orb.append(o)
    reps=[v for v in V if v==min(tr(v,ax*k,by*k) for k in range(5))]
    assert len(orb)==211 and len(reps)==10
    # E=0 is a constant closed-neighborhood membership, including the diagonal.
    # A cover of seven objects by <=4 cops must save >=3 singletons. Its
    # disjoint nonsingleton parts contain a 4, a 3+2, or a 2+2+2.
    aux=210
    clauses=set()
    for r in reps:
        h=ns[r]
        A={}
        for g in pairs+trip:
            aux+=1
            A[g]=aux
        for d in V:
            if d==r:
                continue
            e=[E[d][u] for u in h]
            for g in pairs+trip+quad:
                needed=sorted({-e[i] for i in g if e[i]})
                clauses.add(tuple(needed+([A[g]] if len(g)<4 else [])))
        for a in trip:
            for b in pairs:
                if set(a).isdisjoint(b):
                    clauses.add((-A[a],-A[b]))
        for a,b,c in match3:
            clauses.add((-A[a],-A[b],-A[c]))
    s=Solver(name="cadical195",bootstrap_with=sorted(clauses))
    def random_seed_path():
        while True:
            p=[rng.choice(reps)]
            allow=F
            while len(p)<7:
                end=p[-1]
                cand=list(bits(allow&H[end]))
                if not cand:
                    break
                p.append(rng.choice(cand))
                allow &= ~(H[end]|1<<end)
            if len(p)==7:
                return p
    def path_clause(p,g):
        lits=set()
        for i,j in pairs:
            u,v=p[i],p[j]
            on=(j==i+1)
            assert bool(g[u]>>v&1)==on
            e=E[u][v]
            if e:
                lits.add(-e if on else e)
            else:
                assert on
        assert not any(-l in lits for l in lits)
        return tuple(sorted(lits))
    def path_search(g):
        def ext(v,allowed,p):
            if len(p)==7:
                yield p
                return
            nxt=allowed&~(g[v]|1<<v)
            for w in bits(g[v]&allowed):
                yield from ext(w,nxt,p+[w])
        found=set()
        for r in reps:
            n=0
            for p in ext(r,F,[r]):
                c=path_clause(p,g)
                if c not in found:
                    found.add(c)
                    n+=1
                if n==6:
                    break
        return found
    # Prove infeasibility first using only paths whose six edges are in H.
    # Mixed paths, if needed, are blocked using all 21 pair statuses.
    seed=set()
    mixed=set()
    models=0
    status="unresolved"
    for target in (16,64,256,1024,4096,16000,50000):
        while len(seed)<target:
            c=path_clause(random_seed_path(),H)
            if c not in seed:
                seed.add(c)
                s.add_clause(c)
        s.conf_budget(18000)
        ans=s.solve_limited()
        if ans is False:
            status="UNSAT"
            break
        if ans is True:
            model=set(s.get_model())
            g=H.copy()
            for e in range(1,211):
                if e in model:
                    for u,v in orb[e]:
                        add(g,u,v)
            cuts=path_search(g)
            models+=1
            if not cuts:
                for r in reps:
                    for ds in combinations([u for u in V if u!=r],4):
                        blocked=0
                        for d in ds:
                            blocked |= g[d]|1<<d
                        assert H[r]&~blocked
                print("COUNTEREXAMPLE",ax,by,"orbit ids (lex first pair order)",
                      [e for e in range(1,211) if e in model],
                      "open neighborhoods",list(map(hex,g)),flush=True)
                status="P7-free, verified local certificate"
                break
            for c in sorted(cuts-mixed):
                s.add_clause(c)
            mixed.update(cuts)
        if monotonic()-t0>94:
            break
    while status=="unresolved" and monotonic()-t0<97:
        s.conf_budget(22000)
        ans=s.solve_limited()
        if ans is False:
            status="UNSAT"
            break
        if ans is None:
            continue
        M=set(s.get_model())
        g=H.copy()
        for e in range(1,211):
            if e in M:
                for u,v in orb[e]:
                    add(g,u,v)
        cs=path_search(g)
        models+=1
        if not cs:
            print("PATH-FREE LOCAL MODEL",ax,by,list(map(hex,g)),flush=True)
            status="path-free local model"
            break
        for c in sorted(cs-mixed):
            s.add_clause(c)
        mixed.update(cs)
    print("translation", (ax,by),"exact local-cover clauses",len(clauses),
          "base-P7 clauses",len(seed),"additional witness clauses",len(mixed),
          "models inspected",models,"joint status",status,
          "seconds",round(monotonic()-t0,2),flush=True)
    s.delete()

for direction in ((1,0),(0,1)):
    search(*direction)
```
