```python
# Test context-independent word reductions. If one short strip simulates
# another at BOTH ends, it may replace it anywhere in a longer word, for
# every seed, suffix, and matching. Independently validate the successful
# single-rung reductions by enumerating the two-column ladder transfer.
import itertools, time
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

ops = tuple(itertools.combinations(range(5), 2))
perms = tuple(itertools.permutations(range(5)))
radii = (1, 1, 2, 3)
def rename(w,p):
    return tuple(tuple(sorted((p[i],p[j]))) for i,j in w)
def key(w):
    return min(v for p in perms for t in (w,w[::-1]) for v in (rename(t,p),))
def strip(w):
    g=nx.Graph()
    rails=[[] for _ in range(5)]
    for k,(i,j) in enumerate(w):
        x,y=2*k,2*k+1
        g.add_edge(x,y)
        for h,v in ((i,x),(j,y)):
            if rails[h]: g.add_edge(rails[h][-1],v)
            rails[h].append(v)
    used=[a for a in rails if a]
    # The vertices outside this strip that are incident to these slots
    # are distinct. Opposite-side outside endpoints cannot be adjacent:
    # every direct wire bypassing the strip is an INACTIVE rail, and its
    # two outside endpoints are distinct from the active endpoints.
    slots=tuple(a[0] for a in used)+tuple(a[-1] for a in used)
    return g,slots

def prepare(w):
    g,p=strip(w); n=len(g)
    ds=[[100]*n for _ in range(n)]
    for u,row in nx.all_pairs_shortest_path_length(g):
        for v,d in row.items(): ds[u][v]=d
    cnf=[]
    for u in g:
        row=[4*u+c+1 for c in range(4)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in itertools.combinations(row,2))
        for v in range(u):
            cnf.extend([-row[c],-(4*v+c+1)] for c,r in enumerate(radii) if ds[u][v]<=r)
    return n,p,ds,cnf

def reference(w):
    n,p,ds,cnf=prepare(w)
    rows=set()
    with Minisat22(bootstrap_with=cnf) as s:
        while s.solve():
            m=set(s.get_model())
            word=tuple(next(c for c in range(4) if 4*u+c+1 in m) for u in range(n))
            s.add_clause([-(4*u+c+1) for u,c in enumerate(word)])
            if next((c for c in word if c<2),0)==1: continue
            rows.add(tuple((word[u],min([2]+[ds[u][v] for v in range(n) if word[v]==2]),
                                    min([3]+[ds[u][v] for v in range(n) if word[v]==3])) for u in p))
    # Strong requirements first; an inclusion failure is only a failed
    # rewrite, not a graph obstruction.
    return p,ds,sorted(rows,key=lambda a:-sum(c+d for h,c,d in a))

def simulate(ref,dest):
    old,od,rows=ref
    n,p,ds,cnf=prepare(dest)
    assert len(old)==len(p) and len(set(p))==len(p)
    # No new exterior-exterior conflict through the strip: it suffices to
    # preserve terminal distances truncated at 2 (two attachment edges).
    if any(min(2,ds[u][v])<min(2,od[a][b])
           for u,a in zip(p,old) for v,b in zip(p,old)):
        return False,0
    # For paths with one crossing preserve truncated clearances jointly.
    # A two-crossing path between distinct new interior D vertices would
    # use a single exterior edge between same-side outside endpoints;
    # the two corresponding old D terminals are distinct on that side.
    # Three crossings are impossible within distance 3 in the destination.
    lit={}
    for i,u in enumerate(p):
        for h in range(4):
            for c in range(3):
                for d in range(4):
                    lit[i,h,c,d]=[4*u+h+1]+[-(4*v+hh+1) for hh,r in ((2,c),(3,d))
                                            for v in range(n) if ds[u][v]<r]
    with Minisat22(bootstrap_with=cnf) as s:
        for i,row in enumerate(rows):
            assumptions=[v for j,(h,c,d) in enumerate(row) for v in lit[j,h,c,d]]
            if not s.solve(assumptions=assumptions): return False,i+1
    return True,len(rows)

# For one rail pair, compute the exact same inclusion without SAT. This
# also checks the universal-lifting certificate for arbitrary run lengths.
def ladder_rows(n):
    columns=tuple(itertools.permutations(range(4),2)); out=set()
    def rec(t):
        if len(t)==n:
            if next((c for col in t for c in col if c<2),0)==1:return
            slots=[(0,0),(0,1),(n-1,0),(n-1,1)]
            a=[]
            for i,j in slots:
                a.append((t[i][j],*[min([r]+[abs(i-k)+int(j!=l) for k,v in enumerate(t)
                                                for l,h in enumerate(v) if h==c])
                                    for c,r in ((2,2),(3,3))]))
            out.add(tuple(a));return
        for a in columns:
            if all(h!=old or len(t)-i+int(j!=k)>radii[h]
                   for i in range(max(0,len(t)-3),len(t)) for k,old in enumerate(t[i])
                   for j,h in enumerate(a)):
                rec(t+(a,))
    rec(())
    # The A/B convention above used the whole colouring; restore both signs.
    return out|{tuple((h^1 if h<2 else h,c,d) for h,c,d in a) for a in out}
def dominates(t,s):
    return all(a==b and c>=d and e>=f for (a,c,e),(b,d,f) in zip(t,s))

st=time.monotonic()
one=(ops[0],)
lads={r:ladder_rows(r) for r in range(1,8)}
for a in (1,2,3,4):
    ref=reference(one*a); answers=[]
    for b in range(a+1,min(7,a+4)+1):
        ss={}
        for t in lads[b]:
            ss.setdefault(tuple(h for h,c,d in t),[]).append(t)
        incl=all(any(dominates(t,s) for t in ss.get(tuple(h for h,c,d in s),()))
                 for s in lads[a])
        ok,queries=simulate(ref,one*b)
        assert incl==ok,(a,b,incl,ok)
        answers.append((b,ok))
    print("ladder",a,"boundary profiles",len(lads[a]),"simulators",answers,flush=True)

for k in (1,2,3,4):
    motifs=sorted({key(w) for w in itertools.product(ops,repeat=k)})
    results=Counter(); failures=[]; witnesses={}; calls=0
    for w in motifs:
        ref=reference(w)
        flags=[]
        for name,dest in (("double",w*2),("triple",w*3),("reflected",w+w[::-1]+w)):
            ok,q=simulate(ref,dest); calls+=q
            if ok:flags.append(name)
        code="".join(str(ops.index(a)) for a in w)
        results[tuple(flags)]+=1
        witnesses.setdefault(tuple(flags),code)
        if not flags:failures.append(code)
    print("motif length",k,"orbits",len(motifs),"successful rule combinations",dict(results),
          "one representative each",witnesses,"first failures",failures[:12],
          "joint profile SAT queries",calls,"seconds",round(time.monotonic()-st,2),flush=True)
```
