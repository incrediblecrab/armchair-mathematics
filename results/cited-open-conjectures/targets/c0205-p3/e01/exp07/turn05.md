```python
from itertools import combinations
from collections import Counter, deque
from random import Random
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4
from pysat.card import ITotalizer

V = tuple(range(8))
E = tuple((u,v) for u in V for v in V if u != v)
idx = {e:i+1 for i,e in enumerate(E)}
O, I = (0,1,2), (3,4,5)
cap = (140,69,138,176,97,82,56,71)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def portmask(p):
    return sum(1<<u for u in p)

def solver_for(P):
    il,ol,ir,orr = map(portmask,P)
    cs = set()
    for U in range(1,255):
        outside = tuple(bits(255^U))
        for t in range(3):
            for Z in combinations(outside,t):
                W = 255 ^ (U|portmask(Z))
                if not W:
                    continue
                # Put each whole exterior side on the cheaper side of
                # the cut, deleting exterior mates at that interface.
                cost = (t + min((U&ol).bit_count(),(W&il).bit_count())
                          + min((U&orr).bit_count(),(W&ir).bit_count()))
                if cost <= 2:
                    cs.add(sum(1<<(idx[u,v]-1) for u in bits(U) for v in bits(W)))
    keep = []
    for c in sorted(cs,key=lambda x:(x.bit_count(),x)):
        if not any(d & c == d for d in keep):
            keep.append(c)
    s = Glucose4()
    top = 56
    def fresh():
        nonlocal top
        top += 1
        return top
    high = [fresh() for u in V]
    for u in V:
        for xs,d,guard in (([idx[u,v] for v in V if v!=u],
                             (u in P[1])+(u in P[3]),-high[u]),
                            ([idx[v,u] for v in V if v!=u],
                             (u in P[0])+(u in P[2]),high[u])):
            for k,g in ((3-d,[]),(4-d,[guard])):
                for c in combinations(xs,len(xs)-k+1):
                    s.add_clause([*g,*c])
    opportunity = [[] for _ in range(57)]
    for m in keep:
        c = [j+1 for j in bits(m)]
        s.add_clause(c)
        w = fresh()
        prev = c[0]
        for j,x in enumerate(c[1:],1):
            s.add_clause([-w,-prev,-x])
            if j < len(c)-1:
                f = fresh()
                s.add_clause([-prev,f])
                s.add_clause([-x,f])
                prev = f
        for e in c:
            opportunity[e].append(w)
    ex = []
    for e in range(1,57):
        f = fresh()
        ex.append(f)
        s.add_clause([-e,f,*opportunity[e]])
    for u,v in combinations(V,2):
        if all((u in p)==(v in p) for p in P):
            s.add_clause([-high[v],high[u]])
    tot = ITotalizer(lits=ex,ubound=2,top_id=top)
    s.append_formula(tot.cnf.clauses)
    rhs = list(tot.rhs)
    tot.delete()
    return s,rhs

def chain(n,M,P):
    il,ol,ir,orr = P
    N = 8*(n+2)
    g,h = [0]*N,[0]*N
    def add(u,v):
        assert u!=v and not (g[u]>>v&1)
        g[u] |= 1<<v
        h[v] |= 1<<u
    for u in V:
        for v in bits(cap[u]):
            add(u,v)
            add(N-8+v,N-8+u)
    for t in range(1,n+1):
        for u in V:
            for v in bits(M[u]):
                add(8*t+u,8*t+v)
    for t in range(n+1):
        for u,v in zip(O if t==0 else orr,O if t==n else il):
            add(8*t+u,8*t+8+v)
        for u,v in zip(I if t==n else ol,I if t==0 else ir):
            add(8*t+8+u,8*t+v)
    return g,h

def reach(g,u,Z):
    q = seen = 1<<u
    while q:
        b = q & -q
        x = g[b.bit_length()-1] & ~(seen|Z)
        seen |= x
        q = (q^b)|x
    return seen

def check(g,h):
    N = len(g)
    full = (1<<N)-1
    count = 0
    for t in range(3):
        for z in combinations(range(N),t):
            Z = portmask(z)
            alive = full^Z
            u = (alive&-alive).bit_length()-1
            if reach(g,u,Z)!=alive or reach(h,u,Z)!=alive:
                return False,count
            count += 1
    return True,count

def path(g,u,v,Z):
    pred = {u:u}
    q = deque([u])
    unseen = ~(Z|(1<<u))
    while q:
        w = q.popleft()
        x = g[w]&unseen
        if x>>v&1:
            inner = []
            while w!=u:
                inner.append(w)
                w = pred[w]
            return inner
        unseen ^= x
        for j in bits(x):
            pred[j] = w
            q.append(j)
    return None

def sep(g,h,u,v):
    if g[u].bit_count()<=2:
        return g[u]
    if h[v].bit_count()<=2:
        return h[v]
    P = path(g,u,v,0)
    if P is None:
        return 0
    for a in P:
        A = 1<<a
        Q = path(g,u,v,A)
        if Q is None:
            return A
        for b in Q:
            Z = A|(1<<b)
            if path(g,u,v,Z) is None:
                return Z
    return None

def audit(g,h):
    bad = [[] for _ in range(len(g)//8)]
    cert = 0
    for u in range(len(g)):
        for v in bits(g[u]):
            g[u] ^= 1<<v
            h[v] ^= 1<<u
            Z = sep(g,h,u,v)
            if Z is None:
                assert u//8==v//8
                bad[u//8].append((u%8,v%8))
            else:
                assert Z.bit_count()<=2 and not Z & ((1<<u)|(1<<v))
                assert not reach(g,u,Z)>>v&1
                cert += 1
            g[u] |= 1<<v
            h[v] |= 1<<u
    return bad,cert

# All four ordered port triples up to middle-label permutations, also
# allowing intact middle masks which are not themselves strongly connected.
triples = list(combinations(V,3))
classes = {}
for overlap in range(4):
    ol = tuple(range(overlap))+tuple(range(3,6-overlap))
    for ir in triples:
        for orr in triples:
            P = (O,ol,ir,orr)
            key = tuple(sorted(sum(1<<j for j,p in enumerate(P) if v in p) for v in V))
            classes.setdefault(key,P)
rng = Random(538921)
items = list(classes.values())
rng.shuffle(items)
def priority(P):
    i,o,j,p = map(set,P)
    return len((i|j)&(o|p)), abs(len(i|j)-4)+abs(len(o|p)-4)
items.sort(key=priority)
print("port incidence classes",len(items),flush=True)

best = (3,(76,164,19,49,72,28,129,70),
        ((7,1,5),(6,3,4),(7,1,5),(6,0,4)))
stats = Counter()
deadline = monotonic()+217
for P in items:
    if monotonic()>=deadline or best[0]==0:
        break
    s,rhs = solver_for(P)
    for budget in range(best[0]):
        timer = Timer(max(0.01,min(1.6,deadline-monotonic())),s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(assumptions=[-rhs[budget]],expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        stats[budget,str(ans)] += 1
        if ans is not True:
            if monotonic()>=deadline:
                break
            continue
        model = set(s.get_model())
        M = tuple(sum(1<<v for v in V if u!=v and idx[u,v] in model) for u in V)
        g,h = chain(1,M,P)
        if not check(g,h)[0] or not check(*chain(2,M,P))[0]:
            stats["failed global check"] += 1
            break
        bad,cert = audit(g,h)
        assert len(bad[1])<=budget
        if len(bad[1])<best[0]:
            best = len(bad[1]),M,P
            print("improved",best,"redundant arcs at n=1",bad,flush=True)
        break
    s.delete()

score,M,P = best
print("solver outcomes (None = timeout)",dict(stats),flush=True)
print("cap rows",cap,"transpose right cap; cap O,I",O,I,
      "middle rows",M,"ports (inL,outL,inR,outR)",P,flush=True)
for n in range(12):
    g,h = chain(n,M,P)
    b = [sum(g[v].bit_count()==h[v].bit_count()==3 for v in range(a,a+8))
         for a in range(0,len(g),8)]
    assert sum(b)==0
    strong,count = check(g,h)
    if not strong:
        print(n,"failed strong connectivity after",count,"passed deletion sets")
        continue
    bad,cert = audit(g,h)
    print("n",n,"joint counts",b,"strong deletion sets",count,
          "critical",cert,"three-bypass arcs per bag",list(map(len,bad)),flush=True)
    if n==1:
        print("local labels of noncritical arcs",bad,flush=True)
```
