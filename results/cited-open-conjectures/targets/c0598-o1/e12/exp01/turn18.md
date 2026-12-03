```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

D = (1,2,4,8,15)
g = [sum(1<<(i^d) for d in D) for i in range(16)]
M = [13971,14691,218793,88486,811833,1271194,158357,4746441,30651,14979894,
     13735274,62102117,92052678,311076441,60270934,10795895,3964323484,
     627951980,542236142,101379805]
for j,t in enumerate(M,16):
    for i in bits(t):
        g[i] |= 1<<j
    g.append(t)
n = len(g)
F = (1<<n)-1
N = [b|1<<j for j,b in enumerate(g)]

def img(h,p):
    return sum(1<<p[j] for j in bits(h))

# Only use explicitly verified graph automorphisms to transport cuts.
index = {t&65535:j for j,t in enumerate(M,16)}
group = []
for ar in permutations(D):
    p = [0]
    for b in ar[:4]:
        p += [j^b for j in p]
    for r in range(16):
        q = [j^r for j in p]
        T = [img(t,q) for t in index]
        if all(t in index for t in T):
            q.extend(index[t] for t in T)
            assert all(img(m,q)==g[q[i]] for i,m in enumerate(g))
            group.append(q)
print('certified symmetries preserving the marked base:',len(group),flush=True)

def union(rows,h):
    u = 0
    for j in bits(h):
        u |= rows[j]
    return u

def comp(P,x):
    seen = f = 1<<x
    while f:
        f = P & union(g,f) & ~seen
        seen |= f
    return seen

@lru_cache(120000)
def has_hole(P):
    # Perfect elimination, independent of the earlier rim enumeration.
    # Since the host has no P6, nonchordality gives a C4, C5, or C6.
    while P:
        for i in bits(P):
            s = P & g[i]
            if all(not s & ~N[j] for j in bits(s)):
                P ^= 1<<i
                break
        else:
            return True
    return False

def rooted(P,v,x,a):
    return has_hole(comp(P & ~N[v],x) & ~N[a])

def failures(P):
    for v in bits(P):
        rem = P & ~N[v]
        while rem:
            x = next(bits(rem))
            c = comp(rem,x)
            rem &= ~c
            for a in bits(P):
                if not has_hole(c & ~N[a]):
                    yield (v,x,a)

def clause(h,s):
    return [-(i+1) for i in bits(h)]+[i+1 for i in bits(s)]

# Drop the Clebsch-base retention constraint entirely. Look for ANY
# nonempty proper connected induced subgraph passing the rooted-hole
# test with no dominating triple, induced paw or induced C6.
# First impose all exact domination implications, including order <3.
guard = set()
for k in (1,2,3,4):
    for s in combinations(range(n),k):
        h = sum(1<<j for j in s)
        if k<4 or sorted((g[j]&h).bit_count() for j in s)==[1,2,2,3]:
            guard.add((h,F&~union(N,h)))

def rims6():
    H = set()
    def dfs(s,x,free,used,k):
        if k==5:
            for j in bits(g[s]&g[x]&~used):
                if not g[j] & (used^(1<<s)^(1<<x)):
                    H.add(used|1<<j)
            return
        for y in bits(free&g[x]):
            dfs(s,y,free&~g[x],used|1<<y,k+1)
    for s in range(n):
        dfs(s,s,F^(1<<s),1<<s,1)
    return H
H6 = rims6()
for h in H6:
    guard.add((h,F&~union(N,h)))
print('domination clauses',Counter(h.bit_count() for h,s in guard),
      'induced C6s',len(H6),flush=True)
start = monotonic()
assert not list(failures(F))
with Solver(name='g3', bootstrap_with=[clause(h,s) for h,s in guard]) as so:
    so.add_clause(list(range(1,n+1)))
    so.add_clause(list(range(-n,0)))
    cuts = set()
    kinds = Counter()
    for step in range(20000):
        if not so.solve():
            print('UNSAT: no nonempty proper connected induced subgraph survives.',
                  'models examined',step,'learned cuts',len(cuts),'kinds',dict(kinds),
                  'seconds',round(monotonic()-start,1),flush=True)
            break
        P = sum(1<<(j-1) for j in so.get_model() if 0<j<=n)
        x = next(bits(P))
        c = comp(P,x)
        if c!=P:
            y = next(bits(P&~c))
            choices = [(1<<x|1<<y,union(g,c)&~c)]
            what = 'connectedness'
        else:
            obs = list(failures(P))
            if not obs:
                print('proper joint survivor',list(bits(P)),'models',step,
                      'cuts',len(cuts),'seconds',round(monotonic()-start,1),flush=True)
                break
            choices = []
            tested = set()
            for v,x,a in obs:
                h = 1<<v|1<<x|1<<a
                if h in tested:
                    continue
                q = P
                for j in bits(F&~P):
                    if not rooted(q|1<<j,v,x,a):
                        q |= 1<<j
                choices.append((h,F^q))
                tested.add(h)
                if len(choices)==24:
                    break
            choices = sorted(choices,key=lambda hc:hc[1].bit_count())[:6]
            what = 'rooted hole'
        new = {(img(h,p),img(s,p)) for h,s in choices for p in group}-cuts
        assert new
        for h,s in new:
            so.add_clause(clause(h,s))
        cuts.update(new)
        kinds[what] += len(new)
        if step<5 or step%100==99:
            print('model',step,'order',P.bit_count(),'branch',what,
                  'first repair sizes',[s.bit_count() for _,s in choices],
                  'total cuts',len(cuts),flush=True)
        if monotonic()-start>215:
            print('unfinished unrestricted-deletion check',step+1,dict(kinds),flush=True)
            break
```
