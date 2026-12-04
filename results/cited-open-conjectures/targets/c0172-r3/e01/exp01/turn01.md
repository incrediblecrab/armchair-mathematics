```python
from itertools import permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()
C = range(4)
pc = np.array([i.bit_count() for i in range(16)])
U = np.uint64
# An orbit is an exact (endpoint colors, left mask, right mask) signature.
I = np.full((4, 4, 16, 16), -1, dtype=int)
reps = []
perms = list(permutations(C))
pm = {p: [sum(1 << p[i] for i in C if m >> i & 1) for m in range(16)]
      for p in perms}
for b in (0, 1):
    for x, y in product(range(16), repeat=2):
        if not (x >> b & 1 and y & 1) or I[0,b,x,y] >= 0:
            continue
        j = len(reps)
        reps.append((0,b,x,y))
        for p in perms:
            I[p[0],p[b],pm[p][x],pm[p][y]] = j
S = len(reps)
assert S == 60
bit = np.array([U(1 << i) for i in range(S)])
raw = {}
for a,b in product(C, repeat=2):
    l,r = np.nonzero(I[a,b] >= 0)
    raw[a,b] = l,r,I[a,b,l,r]

tiles = {
    'T': (3, [(0,1),(1,2),(2,0)]),
    'W': (4, [(i,(i+1)%4) for i in range(4)] + [(i,4) for i in range(4)]),
    'O': (3, [(i,j) for i in range(6) for j in range(i+1,6) if j-i != 3])
}
edge = (1,1,sum(1 << int(I[0,b,1<<b,1]) for b in (0,1)))
tensor, bare = {}, {}
accept = {(d,e): sum(1 << i for i,(_,_,x,y) in enumerate(reps)
                     if x.bit_count() >= d and y.bit_count() >= e)
          for d,e in product((1,2,3), repeat=2)}
seamrow = [0]*S
for b in (0,1):
    l,r,ids = raw[0,b]
    good = ((pc[l[:,None] | l] >= 3) & (pc[r[:,None] | r] >= 3))
    for h,k in zip(*np.nonzero(good)):
        seamrow[ids[h]] |= 1 << int(ids[k])

for t,(k,edges) in tiles.items():
    n = 1 + max(max(e) for e in edges)
    N = [{y for x,y in edges if x == i} | {x for x,y in edges if y == i}
         for i in range(n)]
    A = np.zeros((S,)*(k-1), dtype=U)
    leaf = cnt = 0
    mono = Counter()
    for c in product(C, repeat=n):
        m = [sum(1 << h for h in {c[j] for j in ns}) for ns in N]
        if any(m[i].bit_count() < min(3,len(N[i])) for i in range(k,n)):
            continue
        if all(m[i].bit_count() >= min(3,len(N[i])) for i in range(1,k-1)):
            leaf |= 1 << int(I[c[0],c[k-1],m[0],m[k-1]])
            if all(m[i].bit_count() >= min(3,len(N[i])) for i in (0,k-1)):
                cnt += 1
                mono[sum(c[i] == c[(i+1)%k] for i in range(k))] += 1
        # One tile assignment per color-permutation orbit is sufficient.
        if tuple(dict.fromkeys(c)) != tuple(range(len(set(c)))):
            continue
        rr = [raw[c[i],c[i+1]] for i in range(k-1)]
        out = bit[I[c[0], c[k-1], (m[0]|rr[0][0])[:,None], m[k-1]|rr[-1][1]]]
        good = [pc[m[i] | rr[i-1][1][:,None] | rr[i][0]] >= 3
                for i in range(1,k-1)]
        if k == 3:
            vals = out * good[0]
        else:
            vals = out[:,None,:] * good[0][:,:,None] * good[1][None,:,:]
        np.bitwise_or.at(A, np.ix_(*(z[2] for z in rr)), vals)
    tensor[t] = A
    bare[t] = leaf
    print('tile',t,'valid labeled colorings',cnt,'by monochromatic rim edges',
          dict(sorted(mono.items())),'open table',hex(leaf),flush=True)

@lru_cache(None)
def indices(b):
    return np.array([j for j in range(S) if b >> j & 1], dtype=int)

@lru_cache(None)
def partners(b):
    z = 0
    for j in indices(b):
        z |= seamrow[j]
    return z

recipes = {edge: ('E',())}
def expr(q):
    t,ch = recipes[q]
    return t + ('(' + ','.join(expr(h) for h in ch) + ')' if ch else '')

def register(t,ch,b):
    if t == 'T':
        d,e = 2+(ch[0]!=edge),2+(ch[-1]!=edge)
        if ch == (edge,edge):
            b = bare['T']  # The middle vertex needs only two colors here.
    else:
        d=e=3
    q = (d,e,b)
    if q not in recipes:
        recipes[q] = (t,ch)
        if not (b & accept[d,e]):
            print('REJECT root',q,expr(q),flush=True)
            raise SystemExit
    return q

# Independently compare every childless transition to direct enumeration.
for t,(k,_) in tiles.items():
    a = tensor[t]
    for _ in range(k-1):
        a = np.bitwise_or.reduce(a[indices(edge[2])],axis=0)
    q = register(t,(edge,)*(k-1),int(a))
    assert q[2] == bare[t]

def seamcheck(Q):
    real = sorted(q for q in Q if q != edge)
    bs = np.array([q[2] for q in real], dtype=U)
    for i,(_,_,b) in enumerate(real):
        bad = np.flatnonzero((bs[:i+1] & U(partners(b))) == 0)
        if len(bad):
            h = real[int(bad[0])]
            print('REJECT seam',expr(real[i]),expr(h),flush=True)
            raise SystemExit
    return len(real)*(len(real)+1)//2

def minimize(Q):
    groups = defaultdict(list)
    for d,e,b in sorted(Q,key=lambda q:(q[2].bit_count(),q)):
        if not any((v & b) == v for v in groups[d,e]):
            groups[d,e].append(b)
    return {(d,e,b) for (d,e),vs in groups.items() for b in vs}

class Cutoff(Exception):
    pass

def step(Q,deadline):
    qs = sorted(Q)
    inc = np.array([[(b >> i)&1 for i in range(S)] for _,_,b in qs],dtype=bool)
    res = set(Q)
    for t,(k,_) in tiles.items():
        # Merge prefixes only if their full remaining transition tensors
        # coincide. For T also preserve whether the first child is absent.
        level = [(tensor[t],())]
        for j in range(k-2):
            nxt = {}
            for a,prefix in level:
                if monotonic() > deadline:
                    raise Cutoff
                for h in qs:
                    v = np.bitwise_or.reduce(a[indices(h[2])],axis=0)
                    key = (t=='T' and h==edge, v.tobytes())
                    if key not in nxt:
                        nxt[key] = (v,prefix+(h,))
            level = nxt.values()
        for v,prefix in level:
            if monotonic() > deadline:
                raise Cutoff
            out = np.bitwise_or.reduce(np.where(inc,v,U(0)),axis=1)
            for h,b in zip(qs,out):
                res.add(register(t,prefix+(h,),int(b)))
    return res

def run(mode,seconds):
    Q={edge}
    deadline=monotonic()+seconds
    for height in range(1,100):
        try:
            allq = step(Q,deadline)
        except Cutoff:
            print(mode,'cutoff during height',height,'last complete size',len(Q),flush=True)
            return
        R = minimize(allq) if mode=='minimal' else allq
        pairs = seamcheck(R)
        print(mode,'height',height,'distinct before pruning',len(allq),
              'retained',len(R),'real seam pairs passed',pairs,
              'seconds',round(monotonic()-start,2),flush=True)
        if R == Q:
            print(mode,'FIXED POINT','by capped degrees',dict(sorted(Counter(
                  (d,e) for d,e,b in R).items())),flush=True)
            if mode=='minimal' and len(R)<=80:
                for d,e,b in sorted(R):
                    print('minimal table',d,e,hex(b),expr((d,e,b)),flush=True)
            return
        Q=R

run('minimal',75)
run('exact',max(5,265-(monotonic()-start)))
```
