```python
import itertools as it
import time
from collections import Counter, defaultdict, deque
import networkx as nx
from pysat.solvers import Solver

# New topology: arbitrary cyclic or multiply connected contacts, with all
# shared vertices of each block on ONE exposable heptagon. Test a sufficient
# condition for joint maxima: three independent vertices on every marked rim.
# A failure of this condition alone is NOT a counterexample.
start = time.monotonic()
D = [tuple((a+s*x) % 7 for x in range(7)) for s in (1,-1) for a in range(7)]
mul = [[D.index(tuple(p[q[x]] for x in range(7))) for q in D] for p in D]
inv = [next(j for j in range(14) if mul[i][j] == 0) for i in range(14)]
triples = [m for m in range(128) if m.bit_count() == 3
           and all(not (m >> x & 1 and m >> ((x+1)%7) & 1) for x in range(7))]
assert len(triples) == 7

def array(h, desc):
    T = [[0]*h for _ in range(h)]
    for (i,j),v in zip(it.combinations(range(1,h),2),desc):
        T[i][j],T[j][i] = v,inv[v]
    return T

def systems(h):
    # Every pair alignment extends to a dihedral map (including empty or
    # singleton contacts). Gauge-fix maps 0->i to identity by relabeling.
    # Quotient the remaining maps by block permutations and global D7.
    rem = set(it.product(range(14),repeat=(h-1)*(h-2)//2))
    ans = []
    while rem:
        desc = min(rem)
        T = array(h,desc)
        orb = set()
        for perm in it.permutations(range(h)):
            z = perm[0]
            vals = []
            for i,j in it.combinations(perm[1:],2):
                vals.append(mul[inv[T[z][j]]][mul[T[i][j]][T[z][i]]])
            for a in range(14):
                orb.add(tuple(mul[inv[a]][mul[b][a]] for b in vals))
        assert orb <= rem
        rem -= orb
        ans.append((desc,len(orb)))
    return ans

def check(h,desc):
    T = array(h,desc)
    pairs = list(it.combinations(range(h),2))
    E = {}
    endpoints = []
    for i,j in pairs:
        for x,y in enumerate(D[T[i][j]]):
            k = len(endpoints)+1
            E[i,j,x] = E[j,i,y] = k
            endpoints.append((7*i+x,7*j+y))
    clauses = set()
    for i,j,k in it.permutations(range(h),3):
        for x in range(7):
            y = D[T[i][j]][x]
            z = D[T[j][k]][y]
            c = [-E[i,j,x],-E[j,k,y]]
            if z == D[T[i][k]][x]:
                c.append(E[i,k,x])
            clauses.add(tuple(sorted(c)))

    # A tuple of triples is incompatible iff some ACTUAL identification
    # equates an occupied port to an unoccupied one. Require this for EVERY
    # tuple, not just for the restrictions on individual pairs.
    rows = {}
    for i,j in pairs:
        for a,b in it.product(triples, repeat=2):
            rows[i,j,a,b] = tuple(E[i,j,x] for x,y in enumerate(D[T[i][j]])
                                  if ((a>>x) ^ (b>>y)) & 1)
    for ms in it.product(triples,repeat=h):
        c = tuple(v for i,j in pairs for v in rows[i,j,ms[i],ms[j]])
        if not c:
            return 0,None
        clauses.add(c)

    def separate(on):
        parent = list(range(7*h))
        def find(x):
            while parent[x] != x:
                parent[x] = x = parent[parent[x]]
            return x
        for e in on:
            v,w = endpoints[e-1]
            parent[find(v)] = find(w)
        rep = list(map(find,range(7*h)))
        adj = {v:{} for v in set(rep)}
        for v in range(7*h):
            w = 7*(v//7)+(v+1)%7
            a,b = rep[v],rep[w]
            adj[a][b] = (v,w)
            adj[b][a] = (w,v)
        cuts = set()
        for root in adj:
            source = (root,0)
            q = deque([(source,0)])
            prev = {source:None}
            end = (root,1)
            while q and end not in prev:
                (v,p),depth = q.popleft()
                if depth == 5:
                    continue
                for w,origin in adj[v].items():
                    nxt = (w,1-p)
                    if nxt not in prev:
                        prev[nxt] = ((v,p),origin)
                        q.append((nxt,depth+1))
            if end not in prev:
                continue
            path = []
            v = end
            while v != source:
                v,ori = prev[v]
                path.append(ori)
            path.reverse()
            switches = set()
            for a,((v,w),_) in enumerate(zip(path,path[1:]+path[:1])):
                nxt = path[(a+1)%len(path)][0]
                if w != nxt:
                    i,x = divmod(w,7)
                    j,y = divmod(nxt,7)
                    assert i != j and D[T[i][j]][x] == y and E[i,j,x] in on
                    switches.add(-E[i,j,x])
            assert switches
            cuts.add(tuple(sorted(switches)))
        if cuts:
            return cuts,None
        g = nx.Graph()
        g.add_edges_from((a,b) for a,d in adj.items() for b in d)
        disks = g.copy()
        for i in range(h):
            disks.add_edges_from((7*h+i,rep[7*i+x]) for x in range(7))
        classes = defaultdict(list)
        for k,r in enumerate(rep):
            classes[r].append(divmod(k,7))
        return set(), (sorted(c for c in classes.values() if len(c)>1),
                       nx.check_planarity(g)[0],nx.check_planarity(disks)[0])

    cuts = 0
    with Solver(name="g4",bootstrap_with=list(clauses)) as sol:
        while sol.solve():
            on = {v for v in sol.get_model() if v>0}
            bad,wit = separate(on)
            if not bad:
                return cuts,wit
            for c in bad:
                sol.add_clause(c)
            cuts += len(bad)
    return cuts,None

for h in (3,4):
    ss = systems(h)
    print("blocks, alignment systems modulo gauge, modulo all symmetries:",
          h,sum(n for _,n in ss),len(ss),flush=True)
    stats = Counter()
    witnesses = Counter()
    nc = 0
    for idx,(desc,n) in enumerate(ss):
        if time.monotonic()-start > 235:
            print("time cutoff at orbit",idx,"of",len(ss),flush=True)
            break
        cuts,wit = check(h,desc)
        nc += cuts
        if wit is None:
            stats["all girth-admissible contacts have joint triples"] += n
        else:
            classes,planar,disks = wit
            stats["some girth-admissible contacts lack joint triples"] += n
            key = (planar,disks)
            if witnesses[key] < 2:
                print("boundary-only obstruction; maps, actual port classes, "
                      "planar rims, planar with one hub per marked rim:",
                      desc,classes,planar,disks,flush=True)
            witnesses[key] += 1
    print("h, gauge-fixed alignment counts, first-witness planarity per orbit, "
          "short-odd-walk clauses:",h,dict(stats),dict(witnesses),nc,flush=True)
```
