```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
from time import monotonic

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def pats(k):
    tab = {}
    for p in permutations(range(6)):
        A = [0]*6
        for i,j in zip(p,p[1:]):
            A[i] |= 1<<j
            A[j] |= 1<<i
        key = sum((A[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(range(k),2)))
        ms = tuple(A[i] & ((1<<k)-1) for i in range(k,6))
        if k==4:
            ms += (A[4]>>5&1,)
        tab.setdefault(key,set()).add(ms)
    return tab

one,two = pats(5),pats(4)
S = {1,2}|{8*d+j for d in (1,2,4,8,15) for j in range(8)}
labels = [8*i for i in range(16)] + [3,1]
G0 = tuple(sum(1<<j for j,y in enumerate(labels) if (x^y) in S) for x in labels)
def add(G,t):
    return tuple(g|((t>>j&1)<<len(G)) for j,g in enumerate(G))+(t,)
def key(G,sub):
    return sum((G[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(sub,2)))
def roottypes(G):
    n = len(G)
    cs = [[1,2,3,4]]
    for sub in combinations(range(n),5):
        for (m,) in one.get(key(G,sub),()):
            cs.append([-(j+1) if m>>i&1 else j+1 for i,j in enumerate(sub)])
    T = []
    with Solver(name='g3', bootstrap_with=cs) as so:
        so.add_clause([n,-n])
        while so.solve():
            m = so.get_model()[:n]
            T.append(sum(1<<(j-1) for j in m if j>0))
            so.add_clause([-j for j in m])
    return sorted(T)

def groups(sub,on,A):
    g = [A]
    for j in sub:
        g = [u & ~on[j] for u in g]+[u & on[j] for u in g]
    return g

def test(G,T):
    n = len(G)
    old = (1<<n)-1
    N = [g|1<<j for j,g in enumerate(G)]
    allT = (1<<len(T))-1
    on = [sum(1<<i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    E,Z = [allT]*len(T),[allT]*len(T)
    for sub in combinations(range(n),4):
        forb = two.get(key(G,sub))
        if forb:
            g = groups(sub,on,allT)
            for u,w,e in forb:
                if g[w]:
                    rel,allow = (E if e else Z), ~g[w]
                    for i in bits(g[u]):
                        rel[i] &= allow
    @lru_cache(None)
    def anti(h):
        if not h:
            return old,allT
        b = h & -h
        j = b.bit_length()-1
        a,c = anti(h^b)
        return a & ~N[j], c & ~on[j]

    promoted,marked,H = [],[],[]
    for k in (2,3,4,5,6):
        for sub in combinations(range(n),k):
            h = sum(1<<j for j in sub)
            ds = [(G[i]&h).bit_count() for i in sub]
            sd = sorted(ds)
            cyc = k>=4 and sd==[2]*k and (k!=6 or
                not any(G[sub[0]] & G[j] & h for j in bits(G[sub[0]]&h)))
            if cyc:
                H.append(h)
            if k==3 or (k==4 and sd==[1,2,2,3]) or (k==6 and cyc):
                a,c = anti(h)
                if not a:
                    marked.append((h,c))
            if k==2:
                trig = allT
            elif k==3 and sum(ds)>=2:
                trig = 0
                masks = [m for m in range(8) if
                    sorted([d+(m>>l&1) for l,d in enumerate(ds)]+[m.bit_count()])==[1,2,2,3]]
                if masks:
                    g = groups(sub,on,allT)
                    for m in masks:
                        trig |= g[m]
            elif k==5 and sd==[1,1,2,2,2]:
                ends = [i for i,d in zip(sub,ds) if d==1]
                if G[ends[0]]>>ends[1]&1:
                    continue
                trig = allT
                for j,d in zip(sub,ds):
                    trig &= on[j] if d==1 else ~on[j]
            else:
                continue
            if trig:
                ao,ax = anti(h)
                for j in bits(ao):
                    trig &= on[j]
                if trig:
                    promoted.append((trig,ax))

    pool = allT
    seq = [pool.bit_count()]
    while True:
        bad = 0
        for h,c in marked:
            A = c & pool
            if not A:
                return ('closed: no private witness',tuple(bits(h))),seq,None
            for i in bits(pool & ~bad):
                if not (E[i]|Z[i]|1<<i)&A:
                    bad |= 1<<i
        for trig,c in promoted:
            A = c & pool
            for i in bits(trig & pool & ~bad):
                if not Z[i]&A:
                    bad |= 1<<i
        if not bad:
            break
        pool &= ~bad
        seq.append(pool.bit_count())

    # Fix v,x,a on the seed. Paths are allowed to use arbitrary new
    # vertices and to reenter old vertices, even in a different old component.
    # A target is a fresh rim vertex OR any vertex of an all-old residual rim.
    # If some rim is not all-old, aiming at its fresh vertex still costs <=4
    # edges by taking a shortest path in the full component of G-N[v].
    allnodes = old|(pool<<n)
    A = [g|(m<<n) for g,m in zip(G,on)]+[t|(e<<n) for t,e in zip(T,E)]
    def step(f,allowed):
        u = 0
        for i in bits(f):
            u |= A[i]
            if not (allowed & ~u):
                break
        return u & allowed

    forks = []
    for h,c in marked:
        forks.append(((c&pool).bit_count(),('private',tuple(bits(h))),c&pool))
    for v in range(n):
        live = allnodes & ~(N[v]|(on[v]<<n))
        for a in range(n):
            safe = live & ~(N[a]|(on[a]<<n))
            target = safe & ~old
            for h in H:
                if not h & ~safe:
                    target |= h
            # Distinct distances to target, under permissive type adjacency.
            near = [target]
            for d in range(4):
                near.append(near[-1] | step(near[-1],live))
            if live & old & ~near[-1]:
                x = next(bits(live & old & ~near[-1]))
                return ('closed: unreachable rim',(v,x,a)),seq,None
            remaining = live & old
            while remaining:
                x = next(bits(remaining))
                f = D = 1<<x
                while f:
                    f = step(f,live&old) & ~D
                    D |= f
                remaining &= ~D
                if D & target:
                    continue
                # Choose a mandatory first fresh vertex on a shortest
                # connector. Count distinct types, not separate private holes.
                # Consider every root in the old component independently.
                exits = (step(D,live)>>n) & pool
                for x in bits(D):
                    f = visited = 1<<x
                    allowed = 0
                    for j in range(4):
                        allowed |= (step(f,exits<<n) & near[3-j]) >> n
                        f = step(f,D) & ~visited
                        visited |= f
                        if not f:
                            break
                    if not allowed:
                        return ('closed: no first connector',(v,x,a)),seq,None
                    forks.append((allowed.bit_count(),('connector',v,x,a),allowed))
                if not (target & old):
                    for x in bits(D):
                        f = reached = 1<<x
                        for j in range(4):
                            f = step(f,live) & ~reached
                            reached |= f
                        rim = (target & reached)>>n
                        if not rim:
                            return ('closed: no rim type',(v,x,a)),seq,None
                        forks.append((rim.bit_count(),('rim',v,x,a),rim))
    if not forks:
        return ('all seed obligations witnessed',),seq,(T,E,Z,pool,0)
    z,why,M = min(forks,key=lambda q:(q[0],str(q[1])))
    return ('fork',why,z),seq,(T,E,Z,pool,M)

def childtypes(data,i,n):
    T,E,Z,pool,_ = data
    return sorted([T[j] for j in bits(pool & Z[i])] +
                  [T[j]|(1<<n) for j in bits(pool & E[i])])

start = monotonic()
status,seq,data = test(G0,roottypes(G0))
print('root',status,seq,'seconds',round(monotonic()-start,1),flush=True)
T,E,Z,pool,M = data
# Use exact automorphisms preserving square, seed, and selected obligation.
def perm_mask(h,p):
    return sum(1<<p[j] for j in bits(h))
auto = []
for low in permutations((1,2)):
    for high in permutations((4,8,15)):
        pp = [0]
        for t in (low+high)[:4]:
            pp += [i^t for i in pp]
        pp += [16,17]
        if all(pp[z]==z for z in status[1][1:]):
            assert all(perm_mask(g,pp)==G0[pp[j]] for j,g in enumerate(G0))
            auto.append(pp)
by_mask = {T[i]:i for i in bits(M)}
seen = set()
out = Counter()
for m,i in by_mask.items():
    if m in seen:
        continue
    orbit = {perm_mask(m,p) for p in auto}
    assert orbit<=by_mask.keys()
    seen |= orbit
    s,q,ch = test(add(G0,m),childtypes(data,i,len(G0)))
    out[s[0]] += len(orbit)
    print('first connector',m,'equivalent choices',sorted(orbit),
          'result',s,'peeling',q,
          'next admissible masks',[] if ch is None else [ch[0][j] for j in bits(ch[4])][:14],
          'elapsed',round(monotonic()-start,1),flush=True)
print('exhaustive first split',dict(out),'total',len(seen),flush=True)
```
