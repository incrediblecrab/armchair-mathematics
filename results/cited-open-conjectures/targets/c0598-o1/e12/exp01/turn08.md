```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

# Unbounded extensions of the 18-vertex marked triangle/square seed.
# Promote each possible exterior type to an actual vertex. Demand joint
# compatibility with private witnesses for every triple, induced paw and
# induced C6, including those containing the promoted vertex.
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
G = [sum(1<<j for j,y in enumerate(labels) if (x^y) in S) for x in labels]
n = len(G)
old = (1<<n)-1
N = [g|1<<i for i,g in enumerate(G)]
def key(sub):
    return sum((G[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(sub,2)))

from pysat.solvers import Solver
cs = [[1,2,3,4]]
for sub in combinations(range(n),5):
    for (m,) in one.get(key(sub),()):
        cs.append([-(j+1) if m>>i&1 else j+1 for i,j in enumerate(sub)])
T = []
with Solver(name='g3', bootstrap_with=cs) as so:
    so.add_clause([n,-n])
    while so.solve():
        m = so.get_model()[:n]
        T.append(sum(1<<(j-1) for j in m if j>0))
        so.add_clause([-j for j in m])
T.sort()
ext = ((1<<len(T))-1)<<n
on = [sum(1<<(n+i) for i,t in enumerate(T) if t>>j&1) for j in range(n)]
E = [G[i]|on[i] for i in range(n)]+[t|ext for t in T]
Z = [(old & ~N[i]) | (ext & ~on[i]) for i in range(n)]+[(old & ~t)|ext for t in T]
for sub in combinations(range(n),4):
    forbidden = two.get(key(sub))
    if not forbidden:
        continue
    groups = [ext]
    for j in sub:
        groups = [u & ~on[j] for u in groups]+[u & on[j] for u in groups]
    for u,w,e in forbidden:
        R = E if e else Z
        ban = groups[w]
        if ban:
            for i in bits(groups[u]):
                R[i] &= ~ban

@lru_cache(None)
def anti(h):
    if not h:
        return old|ext
    b = h & -h
    return anti(h^b) & Z[b.bit_length()-1]

def paw(ds):
    return sorted(ds)==[1,2,2,3]

demands = []
old_demands = []
H = []
for k in (2,3,4,5,6):
    for sub in combinations(range(n),k):
        h = sum(1<<j for j in sub)
        ds = [(G[i]&h).bit_count() for i in sub]
        # All degree-two vertices induce a cycle unless disconnected.
        cyc = k>=4 and all(d==2 for d in ds)
        if cyc and k==6:
            cyc = not any(G[sub[0]] & G[j] & h for j in bits(G[sub[0]]&h))
        if cyc:
            H.append(h)
        if k==3 or (k==4 and paw(ds)) or (k==6 and cyc):
            if not anti(h)&old:
                old_demands.append((k,h,anti(h)&ext))
        if k==2:
            trigger = ext
        elif k==3:
            trigger = 0
            for m in range(8):
                if paw([d+(m>>l&1) for l,d in enumerate(ds)]+[m.bit_count()]):
                    s = ext
                    for l,j in enumerate(sub):
                        s &= on[j] if m>>l&1 else ~on[j]
                    trigger |= s
        elif k==5 and sorted(ds)==[1,1,2,2,2]:
            # Exclude a disjoint edge + triangle.
            ends = [i for i,d in zip(sub,ds) if d==1]
            if G[ends[0]]>>ends[1]&1:
                continue
            trigger = ext
            for j,d in zip(sub,ds):
                trigger &= on[j] if d==1 else ~on[j]
        else:
            continue
        # A promoted vertex sees every old candidate witness.
        for j in bits(anti(h)&old):
            trigger &= on[j]
        if trigger:
            demands.append((k+1,h,trigger,anti(h)&ext))
print('seed-only witness demands',Counter(k for k,_,_ in old_demands),
      'promoted demand templates',Counter(k for k,_,_,_ in demands),flush=True)

def component(start,avail):
    f = seen = start
    while f:
        u = 0
        for i in bits(f):
            u |= E[i]
            if not (avail & ~seen & ~u):
                break
        f = avail & u & ~seen
        seen |= f
    return seen

pool = ext
for rnd in range(12):
    bad = 0
    why = Counter()
    for k,h,A in old_demands:
        A &= pool
        if not A:
            print('BRANCH CLOSED: seed guard set',list(bits(h)),flush=True)
            break
        for i in bits(pool & ~bad):
            if not (E[i]|Z[i]|1<<i)&A:
                bad |= 1<<i
                why['seed set',k] += 1
    else:
        for k,h,tr,A in demands:
            A &= pool
            for i in bits(tr & pool & ~bad):
                if not Z[i]&A:
                    bad |= 1<<i
                    why['promoted set',k] += 1
        print('peel',rnd,'pool',pool.bit_count(),'pruned',bad.bit_count(),dict(why),flush=True)
        if bad:
            pool &= ~bad
            continue
    break

forks = []
for v in range(n):
    live = Z[v] & (pool|old)
    rem = live & old
    while rem:
        x = (rem & -rem).bit_length()-1
        D0 = component(1<<x,live & old)
        rem &= ~D0
        D = component(1<<x,live)
        boundary = 0
        for j in bits(D0):
            boundary |= E[j]
        boundary &= live & pool
        for a in range(n):
            residual = D & Z[a]
            if any(not h & ~(D0 & Z[a]) for h in H):
                continue
            # A first fresh connector is mandatory whenever the original
            # seed component alone does not meet the obligation.
            forks.append((boundary.bit_count(),'connector',v,x,a,boundary))
            if not any(not h & ~residual for h in H):
                A = residual & pool
                forks.append((A.bit_count(),'rim',v,x,a,A))
for k,h,A in old_demands:
    A &= pool
    forks.append((A.bit_count(),'antiguard',h,-1,-1,A))
for q in sorted(forks,key=lambda q:q[:5])[:15]:
    z,what,v,x,a,A = q
    print('fork',what,(v,x,a),'size',z,'types',[T[j-n] for j in bits(A)][:12])
print('all minimum nonempty fork sizes by obligation class',
      {tag:min(q[0] for q in forks if q[1]==tag) for tag in {q[1] for q in forks}})
```
