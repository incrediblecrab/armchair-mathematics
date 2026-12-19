```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

D = (1,2,4,8,15)
g = [sum(1<<(i^d) for d in D) for i in range(16)]
masks = [13971,14691,218793,88486,811833,1271194,158357,4746441,30651,14979894,
         13735274,62102117,92052678,311076441,60270934,10795895,3964323484,
         627951980,542236142,101379805]
for t in masks:
    j = len(g)
    for i in bits(t):
        g[i] |= 1<<j
    g.append(t)
n = len(g)
F = (1<<n)-1
N = [m | (1<<i) for i,m in enumerate(g)]

def union(rows,s):
    m = 0
    for i in bits(s):
        m |= rows[i]
    return m

def component(s,x):
    seen = f = 1<<x
    while f:
        f = s & union(g,f) & ~seen
        seen |= f
    return seen

def holes():
    H = set()
    def go(s,x,free,used,k):
        if k>=3:
            for j in bits(g[x]&g[s]&~used):
                if not g[j] & (used^(1<<s)^(1<<x)):
                    H.add(used | 1<<j)
        if k<5:
            for j in bits(free&g[x]):
                go(s,j,free&~g[x],used|1<<j,k+1)
    for s in range(n):
        go(s,s,F^(1<<s),1<<s,1)
    return sorted(H)

H = holes()
R = {}
for v in range(n):
    for a in range(v,n):
        safe = F & ~(N[v]|N[a])
        Q = [h for h in H if not h & ~safe]
        R[v,a] = R[a,v] = Q

# Every guard triple, induced paw and induced C6 that is retained
# must retain a vertex outside its closed neighborhood.
guards = []
for k in (3,4):
    for s in combinations(range(n),k):
        h = sum(1<<j for j in s)
        if k==3 or sorted((g[j]&h).bit_count() for j in s)==[1,2,2,3]:
            guards.append((h,F&~union(N,h)))
guards.extend((h,F&~union(N,h)) for h in H if h.bit_count()==6)
def domstats(P):
    return Counter(h.bit_count() for h,w in guards if not h&~P and not w&P)
def dismantlings(P):
    return [(u,v) for u in bits(P) for v in bits(g[u]&P) if not N[u]&P&~N[v]]
def minimum_bicliques(P):
    Q = Counter()
    tris = sum(1<<j for j in bits(P) if any(g[i]&g[j]&P for i in bits(g[j]&P)))
    for s in combinations(bits(P),4):
        h = sum(1<<j for j in s)
        if P&~union(N,h):
            continue
        seen = f = 1<<s[0]
        while f:
            w = 0
            for i in bits(f):
                w |= ~N[i]
            f = h&w&~seen
            seen |= f
        if seen!=h:
            Q[(sum((g[i]&h).bit_count() for i in s)//2,bool(h&tris))] += 1
    return Q

print('full order',n,'degree histogram',dict(Counter(m.bit_count() for m in g)),
      'dominating triples/paws/C6s',dict(domstats(F)),
      'minimum bicliques (induced edges, meets triangle)',dict(minimum_bicliques(F)),
      'ordered dismantlings',dismantlings(F),flush=True)

# Minimize order by exact induced-subgraph search, preserving the 16
# marked base vertices, the hard-branch exclusions, and actual connected
# hole witnesses for EVERY retained triple v,x,a. No assumptions on
# shared holes or whether a connector may enter the second guard's N[a].
def rooted(P,v,x,a):
    comp = component(P&~N[v],x)
    return any(not h & ~comp for h in R[v,a])

def broken(P):
    for v in bits(P):
        rem = P&~N[v]
        while rem:
            x = next(bits(rem))
            comp = component(rem,x)
            rem &= ~comp
            for a in bits(P):
                if not any(not h&~comp for h in R[v,a]):
                    yield v,x,a

def solve(stiff,deadline):
    w = WCNF()
    for i in range(16):
        w.append([i+1])
    for i in range(16,n):
        w.append([-(i+1)],weight=1)
    dedup = set()
    def add(cl):
        c = tuple(sorted(set(cl)))
        if c not in dedup:
            w.append(list(c))
            dedup.add(c)
    for h,m in guards:
        if m&65535:
            continue
        add([-(i+1) for i in bits(h&~65535)]+[i+1 for i in bits(m)])
    if stiff:
        for i in range(n):
            for j in bits(g[i]):
                choices = N[i]&~N[j]
                if not choices&65535:
                    add([-(l+1) for l in (i,j) if l>=16]+[l+1 for l in bits(choices)])
    cuts = 0
    with RC2(w,solver='g3') as sol:
        for rnd in range(500):
            model = sol.compute()
            if model is None:
                print('stiff',stiff,'UNSAT under induced deletions retaining base',
                      'rooted cuts',cuts,flush=True)
                return
            P = sum(1<<(i-1) for i in model if 0<i<=n)
            obs = list(broken(P))
            if not obs:
                assert not domstats(P) and (not stiff or not dismantlings(P))
                print('stiff',stiff,'CERTIFIED MINIMUM',P.bit_count(),'vertices',list(bits(P)),
                      'soft cost',sol.cost,'cuts',cuts,'iterations',rnd,
                      'bicliques',dict(minimum_bicliques(P)),flush=True)
                return
            if rnd<6 or rnd%20==0:
                print('stiff',stiff,'iteration',rnd,'proven lower bound',16+sol.cost,
                      'bad component/guard obligations',len(obs),flush=True)
            newcuts = set()
            for v,x,a in obs:
                if any(c[0] & P == c[0] and not c[1] & P and c[0]==
                       ((1<<v)|(1<<x)|(1<<a))&~65535 for c in newcuts):
                    continue
                q = P
                for j in bits(F&~P):
                    if not rooted(q|(1<<j),v,x,a):
                        q |= 1<<j
                pair = (((1<<v)|(1<<x)|(1<<a))&~65535,F^q)
                if pair not in newcuts:
                    newcuts.add(pair)
                    sol.add_clause([-(i+1) for i in bits(pair[0])]+[i+1 for i in bits(pair[1])])
                    cuts += 1
                if len(newcuts)>=32:
                    break
            assert newcuts
            if monotonic()>deadline:
                print('time limit, proven lower bound',16+sol.cost,'cuts',cuts,flush=True)
                return

t = monotonic()
solve(False,t+105)
solve(True,t+220)
print('elapsed',round(monotonic()-t,1),flush=True)
```
