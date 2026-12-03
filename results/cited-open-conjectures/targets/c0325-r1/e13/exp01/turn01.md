```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

V = range(8)
pairs = list(combinations(V, 2))
triples = list(combinations(V, 3))
ei = {e:i for i,e in enumerate(pairs)}
ti = {t:i for i,t in enumerate(triples)}
tm = [sum(1 << ei[e] for e in combinations(t,2)) for t in triples]
vm = lambda pts: sum(1 << x for x in pts)

def parts(n, hi):
    if not n:
        yield ()
    for j in range(min(n,hi),0,-1):
        for rest in parts(n-j,j):
            yield (j,)+rest

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def group_perms(G):
    sizes = [len(g) for g in G]
    classes = [tuple(i for i,s in enumerate(sizes) if s==n)
               for n in sorted(set(sizes))]
    for blockimages in product(*(permutations(c) for c in classes)):
        target = dict(pair for c,d in zip(classes,blockimages) for pair in zip(c,d))
        for images in product(*(permutations(G[target[i]]) for i in range(len(G)))):
            yield sum(images, ())

def construction_cost(lines):
    line = {e: next((L for L in lines if set(e)<=L),set(e))
            for e in combinations(range(9),2)}
    through = [[vm(L-{v}) for L in lines if v in L] for v in range(9)]
    @lru_cache(None)
    def cost(mask):
        if mask == 511: return 0
        return min(max(0,2-sum((mask&l).bit_count()>=2 for l in through[v]))
                   +cost(mask|1<<v) for v in range(9) if not mask>>v&1)
    return min(cost(vm(f)) for f in combinations(range(9),4)
               if all(len(line[e].intersection(f))==2 for e in combinations(f,2)))

results = []
for sizes in parts(8,8):
    inner = sum(n*(n-1)//2 for n in sizes)
    if 17-inner < 0 or (17-inner)%2: continue
    k = (17-inner)//2
    G = []
    for n in sizes:
        start = sum(map(len,G))
        G.append(tuple(range(start,start+n)))
    g = {x:i for i,A in enumerate(G) for x in A}
    avail = [i for i,t in enumerate(triples) if len({g[x] for x in t})==3]
    if len(avail)<k: continue
    incident = [sum(1<<i for i in avail if tm[i]>>e&1) for e in range(28)]
    conflict = {i:sum([],[]) for i in ()}
    for i in avail:
        z = 0
        for e in bits(tm[i]): z |= incident[e]
        conflict[i] = z
    perms = list(group_perms(G))
    orbit, reps = set(), []
    def visit(chosen, remaining, need):
        if not need:
            if chosen in orbit: return
            ids = list(bits(chosen))
            for p in perms:
                orbit.add(sum(1<<ti[tuple(sorted(p[x] for x in triples[i]))] for i in ids))
            reps.append(tuple(triples[i] for i in ids))
            return
        if remaining.bit_count()<need: return
        eligible = [(q & remaining,e) for e,q in enumerate(incident) if q & remaining]
        if len(eligible)<3*need: return
        deg = [0]*8
        for _,e in eligible:
            a,b = pairs[e]
            deg[a]+=1; deg[b]+=1
        if sum(d//2 for d in deg)<3*need: return
        opts,_ = min(eligible,key=lambda a:(a[0].bit_count(),a[1]))
        for i in bits(opts):
            visit(chosen|1<<i,remaining & ~conflict[i],need-1)
        if len(eligible)>3*need:
            visit(chosen,remaining & ~opts,need)
    visit(0,sum(1<<i for i in avail),k)
    for T in sorted(reps):
        rich = [set(A)|{8} for A in G if len(A)>=2]+list(map(set,T))
        cost = construction_cost(rich)
        S = [set(t) for t in T]+[set(e) for e in pairs if g[e[0]]!=g[e[1]]
                                   and not any(set(e)<=set(t) for t in T)]
        assert len(S)==11
        # Branching score: p and precisely the reds on neither support
        # are potential centers; an anchor minimizing the sorted profile goes first.
        profiles = [tuple(sorted(9-len(L|M) for M in S if M!=L)) for L in S]
        results.append((sizes,T,cost,min(profiles)))
    if reps:
        print("pencil",sizes,"off-p triples",k,"labelled",len(orbit),"orbits",len(reps))
print("total",len(results),"construction-cost distribution",sorted(Counter(x[2] for x in results).items()))
for j,(sizes,T,cost,profile) in enumerate(results):
    print(j,''.join(map(str,sizes)),','.join(''.join(map(str,t)) for t in T),
          "parameters <=",cost,"first center counts",profile[:3])
```
