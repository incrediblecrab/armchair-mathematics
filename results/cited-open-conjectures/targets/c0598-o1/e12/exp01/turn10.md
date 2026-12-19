```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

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
G = tuple(sum(1<<j for j,y in enumerate(labels) if (x^y) in S) for x in labels)
n = len(G)
def add(G,t):
    return tuple(g|((t>>j&1)<<len(G)) for j,g in enumerate(G))+(t,)
def key(G,sub):
    return sum((G[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(sub,2)))
def roottypes(G):
    cs = [[1,2,3,4]]
    for sub in combinations(range(len(G)),5):
        for (m,) in one.get(key(G,sub),()):
            cs.append([-(j+1) if m>>i&1 else j+1 for i,j in enumerate(sub)])
    ans = []
    with Solver(name='g3', bootstrap_with=cs) as so:
        so.add_clause([len(G),-len(G)])
        while so.solve():
            m = so.get_model()[:len(G)]
            ans.append(sum(1<<(j-1) for j in m if j>0))
            so.add_clause([-j for j in m])
    return sorted(ans)

def columns(T,n):
    return [sum(1<<i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
def groups(sub,on,A):
    g = [A]
    for j in sub:
        g = [u & ~on[j] for u in g]+[u & on[j] for u in g]
    return g

def limitpairs(G,on,active,E,Z,subs):
    for sub in subs:
        forb = two.get(key(G,sub))
        if forb:
            g = groups(sub,on,active)
            for u,w,e in forb:
                if g[w]:
                    rel,allow = (E if e else Z), ~g[w]
                    for i in bits(g[u]):
                        rel[i] &= allow

@lru_cache(None)
def pawmasks(ds):
    return [m for m in range(8) if
            sorted([d+(m>>l&1) for l,d in enumerate(ds)]+[m.bit_count()])==[1,2,2,3]]

# Exact old rims and necessary one-promoted-guard witness constraints.
def inspect(G,T,on,E,Z,active):
    n = len(G)
    old = (1<<n)-1
    N = [g|1<<j for j,g in enumerate(G)]
    @lru_cache(None)
    def anti(h):
        if not h:
            return old,active
        b = h & -h
        j = b.bit_length()-1
        a,c = anti(h^b)
        return a & ~N[j], c & ~on[j]
    promoted,marked,H = set(),[],[]
    for k in (2,3,4,5,6):
        for sub in combinations(range(n),k):
            h = sum(1<<j for j in sub)
            ds = tuple((G[i]&h).bit_count() for i in sub)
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
                trig = active
            elif k==3 and pawmasks(ds):
                trig = 0
                g = groups(sub,on,active)
                for m in pawmasks(ds):
                    trig |= g[m]
            elif k==5 and sd==[1,1,2,2,2]:
                ends = [i for i,d in zip(sub,ds) if d==1]
                if G[ends[0]]>>ends[1]&1:
                    continue
                trig = active
                for j,d in zip(sub,ds):
                    trig &= on[j] if d==1 else ~on[j]
            else:
                continue
            if trig:
                ao,ax = anti(h)
                for j in bits(ao):
                    trig &= on[j]
                if trig:
                    promoted.add((trig,ax))
    pool = active
    while True:
        bad = 0
        for h,c in marked:
            A = c & pool
            if not A:
                return None,('no antiwitness',tuple(bits(h)))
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
    # The first four distance layers may use the whole type graph.
    # An actual rim is either entirely old or has at least one fresh vertex.
    A = [g|((col&pool)<<n) for g,col in zip(G,on)]+[t|((e&pool)<<n) for t,e in zip(T,E)]
    allnodes = old|(pool<<n)
    for v in range(n):
        live = allnodes & ~(N[v]|(on[v]<<n))
        roots = live & old
        for a in range(n):
            safe = live & ~(N[a]|(on[a]<<n))
            target = safe & ~old
            for h in H:
                if not h & ~safe:
                    target |= h
            f = seen = target
            for d in range(4):
                if not roots & ~seen or not f:
                    break
                u = 0
                for j in bits(f):
                    u |= A[j]
                    if not roots & ~seen & ~u:
                        break
                f = live & u & ~seen
                seen |= f
            if roots & ~seen:
                return None,('unreachable rim',(v,next(bits(roots & ~seen)),a))
    return pool,None

start = monotonic()
T = roottypes(G)
active = (1<<len(T))-1
on = columns(T,n)
E,Z = [active]*len(T),[active]*len(T)
limitpairs(G,on,active,E,Z,combinations(range(n),4))
pool,err = inspect(G,T,on,E,Z,active)
assert err is None and pool.bit_count()==535
ix = list(bits(pool))
def compact(m):
    return sum(1<<z for z,i in enumerate(ix) if m>>i&1)
E2,Z2 = [compact(E[i]) for i in ix],[compact(Z[i]) for i in ix]
T,E,Z = [T[i] for i in ix],E2,Z2
on = columns(T,n)
d = len(T)
pool = (1<<d)-1
T2 = T+[t|(1<<n) for t in T]
on2 = [m|(m<<d) for m in on]+[pool<<d]
def perm_mask(h,p):
    return sum(1<<p[j] for j in bits(h))
index = {t:i for i,t in enumerate(T)}
Auts = []
for low in permutations((1,2)):
    for high in permutations((4,8,15)):
        p = [0]
        for t in (low+high)[:4]:
            p += [i^t for i in p]
        p += [16,17]
        assert all(perm_mask(g,p)==G[p[j]] for j,g in enumerate(G))
        Auts.append([index[perm_mask(t,p)] for t in T])
# Force every possible exterior vertex in turn, not only a selected
# connector. Reproject its possible co-occurrences back to the root.
# Mutually inconsistent signed pairs never reappear. A type is distinct
# from a vertex: both signs on the diagonal concern two distinct copies.
subs = [s+(n,) for s in combinations(range(n),3)]
for rnd in range(15):
    Enew,Znew = E.copy(),Z.copy()
    gone = seen = 0
    why = Counter()
    for i in bits(pool):
        if seen>>i&1:
            continue
        orb = {a[i] for a in Auts}
        seen |= sum(1<<j for j in orb)
        active = (pool & Z[i]) | ((pool & E[i])<<d)
        e = [(m|(m<<d))&active for m in E]*2
        z = [(m|(m<<d))&active for m in Z]*2
        G1 = add(G,T[i])
        limitpairs(G1,on2,active,e,z,subs)
        survivors,err = inspect(G1,T2,on2,e,z,active)
        if err:
            why[err[0]] += len(orb)
            gone |= sum(1<<j for j in orb)
            continue
        noedge,edge = survivors & ((1<<d)-1),survivors>>d
        for a in Auts:
            j = a[i]
            Enew[j] &= perm_mask(edge,a)
            Znew[j] &= perm_mask(noedge,a)
    # Symmetrize signed coexistence; each orientation is a necessary test.
    for rel in (Enew,Znew):
        for i in bits(pool & ~gone):
            for j in bits(pool & ~gone & ~rel[i]):
                rel[j] &= ~(1<<i)
    newpool,err = inspect(G,T,on,Enew,Znew,pool & ~gone)
    if err:
        print('ROOT CLOSED after singleton consistency round',rnd+1,
              err,'failed anchor types',gone.bit_count(),dict(why),flush=True)
        break
    def pairs(rel,p):
        return sum((rel[i]&p).bit_count() for i in bits(p))
    counts = (newpool.bit_count(),pairs(Enew,newpool),pairs(Znew,newpool))
    prior = (pool.bit_count(),pairs(E,pool),pairs(Z,pool))
    connectors = on[16] & ~on[0] & newpool
    print('round',rnd+1,'(types,ordered edges,ordered nonedges)',prior,'->',counts,
          'failed promoted types',dict(why),'remaining first connectors',
          [T[i] for i in bits(connectors)],'seconds',round(monotonic()-start,1),flush=True)
    if counts==prior or monotonic()-start>210:
        break
    E,Z,pool = Enew,Znew,newpool
```
