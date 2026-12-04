```python
from itertools import combinations
from collections import Counter
from time import monotonic
from random import Random
from pysat.solvers import Solver

V=range(50)
F=(1<<50)-1
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z
def tr(v,a,b):
    return 25*(v//25)+5*((v//5+a)%5)+(v+b)%5
def add(g,u,v):
    g[u]|=1<<v
    g[v]|=1<<u
H=[0]*50
for x in range(5):
    for y in range(5):
        u=5*x+y
        add(H,u,tr(u,0,1))
        add(H,u+25,tr(u+25,0,2))
        for t in range(5):
            add(H,u,25+5*t+(y+(t-x)**2)%5)
E=[[0]*50 for _ in V]
orb=[()]
for u,v in combinations(V,2):
    if H[u]>>v&1 or E[u][v]:
        continue
    o=[(tr(u,a,b),tr(v,a,b)) for a in range(5) for b in range(5)]
    for w,z in o:
        assert not E[w][z]
        E[w][z]=E[z][w]=len(orb)
    orb.append(o)
assert len(orb)==43
reps=(0,25)
ij=list(combinations(range(7),2))
def pathcuts(g,limit):
    def dfs(v,allow,p):
        if len(p)==7:
            yield p
        else:
            nxt=allow&~(g[v]|1<<v)
            for w in bits(g[v]&allow):
                yield from dfs(w,nxt,p+(w,))
    cuts=set()
    for r in reps:
        count=0
        for p in dfs(r,F,(r,)):
            c=tuple(sorted({(-1 if j==i+1 else 1)*E[p[i]][p[j]]
                            for i,j in ij if E[p[i]][p[j]]}))
            assert all(-l not in c for l in c)
            if c not in cuts:
                cuts.add(c)
                count+=1
                if count==limit:
                    break
    return cuts

def cover(cl,target,avail):
    cand=sorted(((cl[d]&target,d) for d in avail),
                key=lambda t:-t[0].bit_count())
    # Equal/subsumed masks do not help a minimum-cardinality cover.
    a=[]
    for m,d in cand:
        if m and not any(m&~u==0 for u,_ in a):
            a.append((m,d))
    def go(t,n):
        if not t:
            return ()
        if not n:
            return
        i=min(bits(t),key=lambda j:len(by[j]))
        for m,d in by[i]:
            rest=t&~m
            if rest.bit_count()>(n-1)*big:
                continue
            b=go(rest,n-1)
            if b is not None:
                return (d,)+b
    big=max((m.bit_count() for m,_ in a),default=0)
    by=[[t for t in a if t[0]>>j&1] for j in V]
    return go(target,4)

t0=monotonic()
seeds=pathcuts(H,None)
print("42 independent nonedge orbits; distinct original-path clauses",len(seeds),flush=True)
s=Solver(name="cadical195",bootstrap_with=sorted(seeds,key=lambda c:(len(c),c)))
aux=42
def var():
    global aux
    aux+=1
    return aux
alive={}
for c in reps:
    for r in V:
        if E[c][r]:
            z=var()
            alive[c,r]=z
            s.add_clause([-z,-E[c][r]])
    s.add_clause([z for (v,r),z in alive.items() if v==c])

# A cop-winning test in the actual game, not failure of original-neighbor
# evasion: W^1(c,c,c,c) must contain a robber r.  For each trapping cop
# move, learn its exact response constraint, valid on other chord masks.
aux_terms={}
def term(t):
    if len(t)==1:
        return next(iter(t))
    k=tuple(sorted(t))
    if k not in aux_terms:
        z=var()
        aux_terms[k]=z
        for l in k:
            s.add_clause([-z,l])
    return aux_terms[k]
def escape_constraint(d,c=None,r=None):
    front=[] if c is None else [-alive[c,r]]+[-E[c][u] for u in d if E[c][u]]
    for w in V:
        es={E[u][w] for u in d}
        if 0 in es:
            continue
        t={-e for e in es}
        if r is not None and E[r][w]:
            if -E[r][w] in t:
                continue
            t.add(E[r][w])
        front.append(term(t))
    s.add_clause(list(set(front)))

counts=Counter()
seencuts=set()
passed=[]
free_examples=[]
status="budget"
rng=Random(235)
while monotonic()-t0<225:
    s.conf_budget(18000)
    ans=s.solve_limited()
    if ans is None:
        counts["budget calls"]+=1
        continue
    if not ans:
        status="UNSAT (after excluding any explicitly listed unresolved masks)"
        break
    model=set(s.get_model())
    m=sum(1<<(e-1) for e in range(1,43) if e in model)
    g=H.copy()
    for i in bits(m):
        for u,v in orb[i+1]:
            add(g,u,v)
    cl=[g[v]|1<<v for v in V]
    cs=pathcuts(g,6)
    if cs:
        assert not cs.intersection(seencuts)
        for q in sorted(cs):
            s.add_clause(q)
        seencuts.update(cs)
        counts["mixed path models"]+=1
    else:
        d=cover(cl,F,V)
        if d is not None:
            assert len(d)<=4 and all(any(cl[u]>>w&1 for u in d) for w in V)
            escape_constraint(d)
            counts["free W0 domination cuts"]+=1
        else:
            cuts=0
            for (c,r),z in alive.items():
                if z not in model:
                    continue
                assert not cl[c]>>r&1
                d=cover(cl,cl[r],list(bits(cl[c])))
                if d is not None:
                    assert len(d)<=4 and all(any(cl[u]>>w&1 for u in d) for w in bits(cl[r]))
                    escape_constraint(d,c,r)
                    cuts+=1
            if cuts:
                counts["free W1 state cut models"]+=1
                counts["W1 state cuts"]+=cuts
            else:
                passed.append(hex(m))
                s.add_clause([-e if e in model else e for e in range(1,43)])
                counts["needs deeper W4"]+=1
                if len(passed)==12:
                    status="collected 12 deeper cases"
                    break
            if len(free_examples)<8:
                free_examples.append((hex(m),len(list(bits(m))),g[0].bit_count(),g[25].bit_count(),cuts))
    if sum(counts.values()) in (100,1000,5000):
        print("progress",dict(counts),round(monotonic()-t0,1),flush=True)
print("42-bit search",status,dict(counts),"mixed path clauses",len(seencuts),
      "auxiliary conjunctions",len(aux_terms),"seconds",round(monotonic()-t0,2))
print("undominated path-free examples (mask, chord orbits, p-degree, q-degree, cuts)",free_examples)
print("UNRESOLVED: path-free undominated masks with a surviving W1 state at both stacked roots",passed)
```
