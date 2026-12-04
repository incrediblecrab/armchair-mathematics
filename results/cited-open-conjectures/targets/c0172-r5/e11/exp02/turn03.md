```python
from itertools import product, combinations
from collections import defaultdict, Counter, deque
from functools import reduce
from operator import or_, and_
from math import prod
from random import Random
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
C = tuple(range(4))
pairs = tuple(combinations(C, 2))
OR = lambda xs: reduce(or_, xs, 0)
bits = lambda xs: OR(1 << x for x in xs)
sat = [15 if x.bit_count() >= 3 else x for x in range(16)]
flags = [bits(i for i, p in enumerate(pairs) if m & (15 ^ bits(p))) for m in range(16)]
def dom(x, y):
    return all(a & b == b for a, b in zip(x, y))
def group(rows):
    g = defaultdict(set)
    for c, m in rows:
        g[c].add(m)
    return g
def prune(rows):
    return frozenset((c, m) for c, ms in group(rows).items() for m in ms
                     if not any(n != m and dom(n, m) for n in ms))
def legal(a, b, c, d, k):
    return (not k & 1 or len({a,b,c}) == 3) and (not k & 2 or len({a,d,c}) == 3)
def first(k):
    return prune(((a,b,c,d), (15 if k else sat[bits((b,c,d))],
                               15 if k&1 else bits((a,c)),
                               15 if k else sat[bits((a,b,d))],
                               15 if k&2 else bits((a,c))))
                 for a,b,c,d in product(C, repeat=4) if legal(a,b,c,d,k))
def extend(T,k):
    return prune(((a,b,e,d), (A, 15 if k&1 else sat[B | 1<<e],
                              15 if k else sat[bits((b,c,d))],
                              15 if k&2 else sat[D | 1<<e]))
                 for (a,b,c,d),(A,B,M,D) in T for e in C
                 if legal(c,b,e,d,k) and (k or sat[M | 1<<e] == 15))
one = [first(k) for k in C]
long = {}
q = deque()
def discover(T,w):
    if T not in long:
        long[T] = w
        q.append(T)
for k,n in product(C,repeat=2):
    discover(extend(one[k],n), (k,n))
while q:
    T = q.popleft()
    for k in C:
        discover(extend(T,k), long[T]+(k,))
assert len(long) == 71
def canonical(x):
    names = tuple(dict.fromkeys(x))
    return all(names.index(c) == c for c in x)
types = []
for T,w in [(one[k],(k,)) for k in C]+list(long.items()):
    for o in (0,1):
        rows = [(c[-o:]+c[:-o], m[-o:]+m[:-o]) for c,m in T if canonical(c[-o:]+c[:-o])]
        deg2 = {(i+o)%4 for i,bit in ((1,1),(3,2)) if len(w)==1 and not w[0]&bit}
        types.append(((o,w),rows,deg2))
def included(A,B):
    return all(c in B and all(any(dom(n,m) for n in B[c]) for m in ms) for c,ms in A.items())
cache = {}
def minimal(exempt,lone):
    key = exempt,lone
    if key not in cache:
        unique = {}
        for label,rows,d2 in types:
            T = prune((c,tuple(0 if i in exempt or i in lone else m[i] for i in C))
                      for c,m in rows if all(m[i].bit_count() >= (2 if i in d2 else 3) for i in lone))
            unique.setdefault(T,label)
        mins = []
        for T,l in sorted(unique.items(),key=lambda z:(len(z[1][1]),z[1])):
            A = group(T)
            if not any(included(B,A) for _,_,B in mins):
                mins = [(b,U,B) for b,U,B in mins if not included(A,B)]
                mins.append((l,T,A))
        cache[key] = [(l,T) for l,T,_ in mins]
    return cache[key]

ring = (0,1,2,3,7,11,15,14,13,12,8,4)
cells = [(v,v+1,v+5,v+4) for v in (0,1,2,4,5,6,8,9,10)]
gridcorners = {0,3,12,15}
def var(v,c): return 4*v+c+1
def neq(u,v): return [[-var(u,c),-var(v,c)] for c in C]
def sees(ns,k):
    return [[var(v,c) for v in sorted(ns) for c in C if c not in p]
            for p in combinations(C,k-1)] if k else []
def exactly(lits):
    return [lits]+[[-a,-b] for a,b in combinations(lits,2)]
def add(adj,u,v):
    adj[u].add(v)
    adj[v].add(u)
def tri(adj,u,v,h):
    add(adj,u,v); add(adj,u,h); add(adj,v,h)

def run(s,seconds):
    path = (ring+ring)[s:s+9]
    per = [minimal(frozenset(i for i,v in enumerate(cell) if v in path),
                   frozenset(i for i,v in enumerate(cell) if v in gridcorners-set(path)))
           for cell in cells]
    sizes = [len(t) for t in per]
    print("path",s,path,"minima",sizes,"product",prod(sizes),flush=True)
    live = set(range(16))-set(path)-gridcorners
    full = OR(63<<(6*v) for v in live)
    tabs,rare = [],[]
    skel = [set() for _ in range(16)]
    proper = []
    for cell,ts in zip(cells,per):
        for u,v in zip(cell,cell[1:]+cell[:1]):
            if v not in skel[u]:
                add(skel,u,v)
                proper += neq(u,v)
        tab = {}
        gs = [group(T) for _,T in ts]
        for x in product(C,repeat=4):
            names = tuple(dict.fromkeys(x))
            perm = names+tuple(c for c in C if c not in names)
            can = tuple(perm.index(c) for c in x)
            ren = [flags[bits(perm[c] for c in C if m>>c&1)] for m in range(16)]
            tab[x] = [tuple(sorted({OR(ren[m[i]]<<(6*v) for i,v in enumerate(cell) if v in live)
                                    for m in g.get(can,())})) for g in gs]
            if 2*sum(map(bool,tab[x])) < len(ts):
                rare.append([-var(v,c) for v,c in zip(cell,x)])
        tabs.append(tab)
    pure = [cl for v in sorted(live) for cl in sees(skel[v],3)]
    base = [[var(path[0],0)],[var(path[1],1)]]
    for u,v in zip(path,path[1:]): base += neq(u,v)
    for j in C:
        for v in path[2*j:2*j+3]: base += neq(16+j,v)
    base += sees(range(16,20),3)
    rng = Random(77433+s)
    def witness(choice):
        adj = [set() for _ in range(20)]
        marked,faces,local = set(),[],[]
        F = list(base)
        for i,j in enumerate(choice):
            o,w = per[i][j][0]
            a,b,c,d = cells[i][o:]+cells[i][:o]
            k = len(w)-1
            q = [a]+list(range(len(adj),len(adj)+k))+[c]
            adj.extend(set() for _ in range(k))
            la,lm = defaultdict(set),set()
            for u,v,m in zip(q,q[1:],w):
                for h,bit in ((b,1),(d,2)):
                    tri(la,u,v,h); tri(adj,u,v,h)
                    if m&bit:
                        F += neq(u,v)+neq(u,h)+neq(v,h)
                        lm.update((u,v,h))
                        faces.append((u,v,h))
            marked.update(lm)
            local.append((la,lm))
        for v,ns in enumerate(adj):
            F += exactly([var(v,c) for c in C])
            if v not in marked and v not in path and not 16<=v<20:
                F += sees(ns,min(3,len(ns)))
        selectors = [4*len(adj)+1+i for i in range(3)]
        for t,mode in zip(selectors,(rare,proper,pure)):
            F.extend([-t]+cl for cl in mode)
        with Solver(name="g4",bootstrap_with=F) as sol:
            for mode in ((0,1,2),(0,1),(0,),(1,2),(1,),(2,),()):
                if sol.solve(assumptions=[selectors[i] for i in mode]): break
            else: return None
            model = set(sol.get_model())
        x = [next(c for c in C if var(v,c) in model) for v in range(len(adj))]
        facts = [OR((63 if v in lm else flags[bits(x[t] for t in la[v])])<<(6*v)
                    for v in cell if v in live) for cell,(la,lm) in zip(cells,local)]
        assert OR(facts)==full
        # Independently build every fan, all tips, and y, then audit the actual
        # open neighborhoods before using this assignment as a box certificate.
        for j in C:
            w = 16+j
            a,b,c = path[2*j:2*j+3]
            tri(adj,a,b,w); tri(adj,b,c,w)
            faces += [(a,b,w),(b,c,w)]
            if j: add(adj,w-1,w)
        y = len(adj)
        adj.append(set())
        x.append(0)
        for w in range(16,20): add(adj,y,w)
        for face in faces:
            t = len(adj)
            miss = set(C)-{x[v] for v in face}
            assert len(miss)==1
            adj.append(set())
            x.append(miss.pop())
            for v in face: add(adj,t,v)
        assert all(len({x[u] for u in ns}) >= min(3,len(ns)) for ns in adj)
        return x,facts,mode

    def box(choice,x,facts):
        opts = [tab[tuple(x[v] for v in cell)] for tab,cell in zip(tabs,cells)]
        g = [max((m for m in opts[i][j] if m&f==f),key=int.bit_count)
             for i,(j,f) in enumerate(zip(choice,facts))]
        S = [1<<j for j in choice]
        order = list(range(9))
        for _ in range(3):
            rng.shuffle(order)
            for i in order:
                req = full & ~OR(g[:i]+g[i+1:])
                allowed,gs = 0,[]
                for j,ms in enumerate(opts[i]):
                    ok = [m for m in ms if m&req==req]
                    if ok:
                        allowed |= 1<<j
                        gs.append(max(ok,key=lambda m:((m&g[i]).bit_count(),m.bit_count(),m)))
                assert allowed&S[i]==S[i]
                S[i],g[i] = allowed,reduce(and_,gs)
        assert OR(g)==full
        assert all(any(m&g[i]==g[i] for m in ms) for i,t in enumerate(opts)
                   for j,ms in enumerate(t) if S[i]>>j&1)
        return S

    ids,offset = [],0
    for n in sizes:
        ids.append(list(range(offset+1,offset+n+1)))
        offset += n
    deadline = monotonic()+seconds
    modes,ranks,nbox = Counter(),Counter(),0
    with Solver(name="g4",bootstrap_with=[cl for ds in ids for cl in exactly(ds)]) as scan:
        while monotonic()<deadline:
            if not scan.solve():
                print("COVERED",s,prod(sizes),"boxes",nbox,"max-matching ranks",sorted(ranks.items()),
                      "seconds since start",round(monotonic()-start,1),flush=True)
                return
            model = set(scan.get_model())
            choice = tuple(next(j for j,a in enumerate(ds) if a in model) for ds in ids)
            w = witness(choice)
            if w is None:
                print("REJECTION",s,path,[ts[j][0] for ts,j in zip(per,choice)],flush=True)
                return
            x,facts,mode = w
            S = box(choice,x,facts)
            lists = [set(C)-{x[v] for v in path[k:k+3]} for k in (0,2,4,6)]
            rank = max(len(set(z)) for z in product(*lists))
            assert rank >= 3
            if nbox==0:
                print("first explicit witness",s,[ts[j][0] for ts,j in zip(per,choice)],
                      "colors",''.join(map(str,x)),"lists",list(map(sorted,lists)),flush=True)
            modes[mode] += 1
            ranks[rank] += 1
            nbox += 1
            block = []
            for ds,mask in zip(ids,S):
                if mask.bit_count()==1: block.append(-ds[mask.bit_length()-1])
                else: block.extend(a for j,a in enumerate(ds) if not mask>>j&1)
            scan.add_clause(block)
            if nbox%1500==0:
                print("progress",s,nbox,round(monotonic()-start,1),flush=True)
    print("TIME LIMIT",s,nbox,"boxes",sorted(ranks.items()),flush=True)

print("closed long tiles",len(long),"seconds",round(monotonic()-start,1),flush=True)
run(0,123)
run(2,max(5,280-(monotonic()-start)))
```
