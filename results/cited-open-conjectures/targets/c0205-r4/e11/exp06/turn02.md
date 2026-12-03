```python
from itertools import combinations
from collections import Counter, defaultdict
from threading import Timer
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

n = 16
V = range(n)
F = (1 << n)-1
B = [(u,(u+j)%n) for u in V for j in (-1,1)]
E = [(u,v) for u in V for v in V if u != v and (u,v) not in B]
pairs = list(combinations(V,2))
def bits(m):
    while m:
        x = m & -m
        yield x.bit_length()-1
        m ^= x

interval = []
for a,b in pairs:
    x = (1<<b)-(1<<(a+1))
    y = F ^ x ^ (1<<a) ^ (1<<b)
    if x and y:
        interval.extend(((x,y),(y,x)))
assert len(interval)==208

cyclecuts = {}
for u,v in B:
    cs = set()
    for a,b in pairs:
        if {a,b} & {u,v}: continue
        alive = F ^ (1<<a) ^ (1<<b)
        todo = alive
        comps = []
        while todo:
            start = todo & -todo
            stack = [start.bit_length()-1]
            todo ^= start
            comp = start
            while stack:
                i = stack.pop()
                for j in ((i-1)%n,(i+1)%n):
                    if {i,j} == {u,v} or not (todo>>j & 1): continue
                    todo ^= 1<<j
                    comp |= 1<<j
                    stack.append(j)
            comps.append(comp)
        U = next(z for z in comps if z>>u & 1)
        W = next(z for z in comps if z>>v & 1)
        if U==W: continue
        for x in {U,alive^W}:
            y = alive^x
            if min(x.bit_count(),y.bit_count()) >= 2:
                cs.add((x,y))
    cyclecuts[u,v] = sorted(cs)

def reps():
    seen = set()
    ans = defaultdict(list)
    for t in combinations(V,n//2):
        T = sum(1<<u for u in t)
        if T in seen: continue
        for j in V:
            for d in (-1,1):
                g = sum(1<<((d*u+j)%n) for u in t)
                seen.update((g,F^g))
        h = sum(1 for u,v in B if T>>u & 1 and not (T>>v & 1))
        ans[h].append(T)
    return ans

def replay(p,m):
    A = set(B)|set(enumerate(p))|set(m)
    assert len(A)==56
    deg = [(sum(v==i for u,v in A),sum(u==i for u,v in A)) for i in V]
    assert Counter(deg)=={(3,4):8,(4,3):8}
    Ss = [s for t in range(3) for s in combinations(V,t)]
    def reach(G,i,s):
        seen = {i}
        stack = [i]
        while stack:
            for v in G[stack.pop()]:
                if v not in seen and v not in s:
                    seen.add(v)
                    stack.append(v)
        return seen
    def adj(A):
        return [{v for u,v in A if u==i} for i in V]
    G,R = adj(A),adj({(v,u) for u,v in A})
    for s in Ss:
        i = next(i for i in V if i not in s)
        assert len(reach(G,i,s))==len(reach(R,i,s))==n-len(s)
    cert = {}
    for u,v in sorted(A):
        G[u].remove(v)
        for s in Ss:
            if u not in s and v not in s and v not in reach(G,u,s):
                cert[u,v]=s
                break
        G[u].add(v)
    print("REPLAY",p,m,deg,"connected deletions",len(Ss),"critical",len(cert),
          "dispensable",sorted(A-cert.keys()),flush=True)
    if len(cert)==56:
        print("CANDIDATE separators",sorted(cert.items()),flush=True)
    return len(cert)

def run(T,cap):
    H = F^T
    pool = IDPool()
    C = []
    def card(xs,k):
        if k>=len(xs): return []
        return CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses
    def one(xs):
        C.append(xs)
        C.extend(card(xs,1))
    p = {e:pool.id(('p',e)) for e in E}
    m = {e:pool.id(('m',e)) for e in E if T>>e[0]&1 and H>>e[1]&1}
    z = p.copy()
    for e,i in m.items():
        a = p[e]
        b = z[e] = pool.id(('z',e))
        C.extend(([-a,-i],[-a,b],[-i,b],[a,i,-b]))
    for u in V:
        one([i for (v,w),i in p.items() if u==v])
        one([i for (v,w),i in p.items() if u==w])
        one([i for e,i in m.items() if u in e])
    # At least one permutation arc lacks its reverse.
    asym = []
    for (u,v),i in p.items():
        w = pool.id(('asym',u,v))
        C.extend(([-w,i],[-w,-p[v,u]]))
        asym.append(w)
    C.append(asym)
    heavyB = [e for e in B if T>>e[0]&1 and H>>e[1]&1]
    # The heavy forest has 16 vertices, eight matching edges, and |heavyB| cycle edges.
    C.extend(card([p[e] for e in m],7-len(heavyB)))
    # Share a literal for "row u has an outgoing chord into the masked columns".
    cache = {}
    def row(u,y):
        key = (u, y & sum(1<<v for v in V if (u,v) in p))
        if key in cache: return cache[key]
        xs = [z[u,v] for v in bits(key[1])]
        if len(xs)<=1: r = xs[0] if xs else 0
        else:
            r = pool.id(('row',key))
            C.extend([-i,r] for i in xs)
            C.append([-r,*xs])
        cache[key] = r
        return r
    domain = defaultdict(list)
    for x,y in interval:
        rows = [r for u in bits(x) if (r:=row(u,y))]
        C.append(rows)
        if min(x.bit_count(),y.bit_count())<2: continue
        es = [e for e in m if x>>e[0]&1 and y>>e[1]&1]
        if not es: continue
        w = pool.id(('unique',x,y))
        # A witness cuts exactly one chord, which must be heavy.
        for u in bits(x):
            r = row(u,y & T) if T>>u&1 else row(u,y)
            if r: C.append([-w,-r])
        C.extend(cl+[-w] for cl in card(rows,1))
        for u in bits(x & T):
            # Two crossings in the sole row require BOTH its P and M to cross.
            pi = [p[u,v] for v in bits(y & H) if (u,v) in m]
            mi = [m[u,v] for v in bits(y & H) if (u,v) in m]
            if len(pi)>1:
                b = pool.id(('two',x,y,u))
                C.extend([-w,-i,b] for i in pi)
                C.extend([-w,-i,-b] for i in mi)
        for e in es: domain[e].append(w)
    for e in m: C.append([-z[e],*domain[e]])
    for e in heavyB:
        ws = []
        for x,y in cyclecuts[e]:
            if any(not any((i,j) in m and not (x>>i&1 and y>>j&1)
                           for i,j in ([(u,v) for v in bits(H)] if T>>u&1 else
                                       [(v,u) for v in bits(T)])) for u in V):
                continue
            w = pool.id(('cycle',e,x,y))
            ws.append(w)
            C.extend([-w,-r] for u in bits(x) if (r:=row(u,y)))
        C.append(ws)
    with Solver(name='cadical195',bootstrap_with=C) as sol:
        sol.conf_budget(cap)
        res = sol.solve_limited()
        if res:
            model = set(sol.get_model())
            pp = [next(v for v in V if p.get((u,v),0) in model) for u in V]
            mm = sorted(e for e,i in m.items() if i in model)
            print("SAT",hex(T),flush=True)
            assert replay(pp,mm)==56
        return res,sol.accum_stats()['conflicts']

orbs = reps()
print("type orbits by heavy cycle-arc count",sorted((d,len(ms)) for d,ms in orbs.items()),flush=True)
start = time.monotonic()
for d in (2,4,6):
    ms = orbs[d]
    outcomes = defaultdict(list)
    for j,T in enumerate(ms):
        if time.monotonic()-start>235: break
        res,c = run(T,18000 if d<=4 else 10000)
        outcomes[str(res)].append((hex(T),c))
        if j==0 or res is True:
            print("first/positive",d,hex(T),res,c,"elapsed",round(time.monotonic()-start,1),flush=True)
        if res is True: break
    print("heavy cycle count",d,"results",dict(outcomes),flush=True)
    if outcomes.get('True'): break
```
