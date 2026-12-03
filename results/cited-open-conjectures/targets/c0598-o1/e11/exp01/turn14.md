```python
from itertools import combinations, permutations, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import defaultdict, Counter
from time import monotonic
import numpy as np

M = [0,1,1,1,1,18,20,24,104,164,194,104,164,194,120,18833,9249,4673,46616,32888]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def mask(it):
    return sum(1<<j for j in it)
def union(it):
    return reduce(or_,it,0)
def lift(T,m):
    return mask(T[i] for i in bits(m))
A = M.copy()
for i,s in enumerate(M):
    for j in bits(s):
        A[j] |= 1<<i
n = len(A)
N = [s|1<<i for i,s in enumerate(A)]
adj = [tuple(bits(s)) for s in N]

# Test whether the rooted replies to DIFFERENT moves can coexist in one
# completion. A pair of types can be incompatible even when BOTH choices
# of their mutual edge are initially left open. Each exclusion below has
# a six-vertex certificate for each disallowed value of that edge.
I = {k:list(combinations(range(k),2)) for k in (4,5)}
bad5 = defaultdict(set)
bad4 = [defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    E = set(tuple(sorted(t)) for t in zip(p,p[1:]))
    def shape(k):
        return mask(j for j,t in enumerate(I[k]) if t in E)
    def sub(v,k):
        return mask(j for j in range(k) if (j,v) in E)
    bad5[shape(5)].add(sub(5,5))
    bad4[int((4,5) in E)][shape(4)][sub(4,4)].add(sub(5,4))
def pat(T):
    return mask(j for j,(a,b) in enumerate(I[len(T)]) if A[T[a]]>>T[b]&1)
arr = np.arange(1,16,dtype=np.int32)
for i in range(4,n):
    arr = np.concatenate((arr,arr|(1<<i)))
    for t in combinations(range(i),4):
        T = t+(i,)
        for s in bad5.get(pat(T),()):
            arr = arr[(arr&mask(T))!=lift(T,s)]
arr.sort()
P = list(map(int,arr))
K = len(P)
V = (1<<K)-1
ix = {t:i for i,t in enumerate(P)}
seed = mask(set(ix[t] for t in N))
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
B = [pack((arr&(1<<i))!=0) for i in range(n)]
def rows(edge):
    rects = {}
    for T in combinations(range(n),4):
        rel = bad4[edge].get(pat(T))
        if not rel:
            continue
        v = arr&mask(T)
        cls = {s:pack(v==lift(T,s)) for s in range(16)}
        for s,L in rel.items():
            left,right = cls[s],union(cls[t] for t in L)
            if left and right:
                rects[left] = rects.get(left,0)|right
    W = (K+63)//64
    F = np.full((K,W),np.uint64((1<<64)-1),dtype=np.uint64)
    F[:,-1] = np.uint64((1<<((K-1)%64+1))-1)
    for left,right in rects.items():
        ids = np.unpackbits(np.frombuffer(left.to_bytes((K+7)//8,'little'),dtype='u1'),
                            bitorder='little')[:K].nonzero()[0]
        w = np.frombuffer(right.to_bytes(8*W,'little'),dtype='<u8')
        for z in range(0,len(ids),160):
            F[ids[z:z+160]] &= ~w
    return [int.from_bytes(w.tobytes(),'little') for w in F]

E = rows(1)
Z = rows(0)
Co = [e|z for e,z in zip(E,Z)]
assert all(Co[i]==V for i in bits(seed))
assert all(e>>i&1 for i,e in enumerate(E))
print("types, mutually incompatible unordered pairs, forced-edge pairs, forced-nonedge pairs:",
      K,sum((V^s).bit_count() for s in Co)//2,
      sum((e&~z&~(1<<i)).bit_count() for i,(e,z) in enumerate(zip(E,Z)))//2,
      sum((z&~e&~(1<<i)).bit_count() for i,(e,z) in enumerate(zip(E,Z)))//2,flush=True)

@lru_cache(maxsize=24000)
def dil(s):
    w = 0
    for j in bits(s):
        w |= E[j]
        if w==V:
            break
    return w

D = range(4)
requests = []
for i in D:
    C = tuple(j for j in D if j!=i)
    for T in sorted({tuple(sorted(t)) for t in product(*(adj[c] for c in C))}):
        requests.append((i,T))
def oracle(active):
    @lru_cache(None)
    def guards(a,b):
        rem = active & ~(B[a]|B[b])
        safe = [rem & ~B[c] for c in range(n)]
        x = safe
        while True:
            w = [dil(s) for s in x]
            y = [reduce(and_,(w[j] for j in adj[c]),s) for c,s in enumerate(safe)]
            if y==x:
                return x
            x = y
    @lru_cache(None)
    def joint(T):
        a,b,c = T
        return guards(a,b)[c]&guards(a,c)[b]&guards(b,c)[a]
    return lambda i,T: B[4+i]&joint(T)

def requirements(active,reqs):
    f = oracle(active)
    d = {}
    for i,T in reqs:
        s = f(i,T)
        if not s:
            return [(0,(i,T))]
        d.setdefault(s,(i,T))
    # Supersets are redundant for coexistence, not for the game oracle.
    keep = []
    for s,k in sorted(d.items(),key=lambda z:z[0].bit_count()):
        if not any(t&s==t for t,_ in keep):
            keep.append((s,k))
    return keep
end = monotonic()+210
full = requirements(V,requests)
print("minimal full-domain response clauses, size histogram:",
      len(full),sorted(Counter(s.bit_count() for s,k in full).items()),flush=True)
for s,k in full:
    if s.bit_count()<=2:
        print("mandatory disjunction",k,[P[j] for j in bits(s)],flush=True)

def propagate(active,reqs,log=False):
    for roundno in range(K+1):
        cs = requirements(active,reqs)
        nxt = active
        for s,k in cs:
            if not s:
                return 0,k,cs
            covered = 0
            for j in bits(s):
                covered |= Co[j]
                if nxt & ~covered == 0:
                    break
            nxt &= covered
            if not nxt or nxt&seed!=seed:
                return 0,k,cs
        if log:
            print("simultaneous compatibility round",roundno,"active",active.bit_count(),
                  "remaining",nxt.bit_count(),"minimal clauses",len(cs),flush=True)
        if nxt==active:
            return nxt,None,cs
        active = nxt
    raise AssertionError

active,bad,cs = propagate(V,requests,True)
print("joint root result:",active.bit_count(),"first impossible (omission,move):",bad,flush=True)
if not active:
    for i in D:
        a,k,cc = propagate(V,[q for q in requests if q[0]==i])
        print("single marked root",i,"types after closure",a.bit_count(),"failure",k,flush=True)
else:
    # Each branch asserts the presence of its first selected type and
    # excludes earlier alternatives; only actual incompatibilities are pruned.
    # No order cutoff. A frontier or an abstraction survivor is NOT an exclusion.
    stack = [(active,seed,())]
    stats = Counter()
    deepest = 0
    while stack and monotonic()<end:
        a,chosen,path = stack.pop()
        deepest = max(deepest,len(path))
        a,k,cc = propagate(a,requests)
        if not a:
            stats['closed by guard/coexistence contradiction'] += 1
            if stats['closed by guard/coexistence contradiction']<=5:
                print("closed selection",path,"failure",k,flush=True)
            continue
        avail = [(s,key) for s,key in cc if not s&chosen]
        if avail:
            s,key = avail[0]
        else:
            f = oracle(chosen)
            fail = next(((i,T) for i,T in requests if not f(i,T)),None)
            if fail is None:
                print("compatible abstract witness support (not a graph):",
                      [P[j] for j in bits(chosen&~seed)],flush=True)
                stats['abstract support found'] += 1
                break
            i,T = fail
            allowed = chosen
            def shrink(g):
                global allowed
                if not g:
                    return 0
                if not oracle(allowed|g)(i,T):
                    allowed |= g
                    return 0
                if g&(g-1)==0:
                    return g
                ids = list(bits(g))
                h = mask(ids[:len(ids)//2])
                return shrink(h)|shrink(g^h)
            s = shrink(a&~chosen)
            key = fail
            assert s and not oracle(a^s)(i,T)
        if not path:
            print("first disjoint split",key,[P[j] for j in bits(s)],flush=True)
        kids = []
        for j in bits(s):
            b = 1<<j
            kids.append((a&Co[j],chosen|b,path+(P[j],)))
            a &= ~b
        stack.extend(reversed(kids))
        stats['splits'] += 1
    print("disjoint-search counts",dict(stats),"pending",len(stack),"deepest",deepest,flush=True)
```
