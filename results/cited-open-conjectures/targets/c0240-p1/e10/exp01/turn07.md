```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def rot(m,t,n):
    return (m >> t) | ((m & ((1<<t)-1)) << (n-t))

def base_freq(n,D):
    single = [sum(1<<((x-y)%n) for y in D) for x in D]
    P = [0]*1024
    for H in range(1,1024):
        b = H & -H
        v = single[b.bit_length()-1]
        P[H] = v if H==b else P[H-b]&v
    f = Counter(P[1:])
    assert all(m&1 for m in f) and sum(f.values())==1023
    return f

def live(n,f):
    out = []
    anchors = {min(rot(m,t,n) for t in bits(m)) for m in f if m.bit_count()>=2}
    for A in anchors:
        k = A.bit_count()
        eligible = [(m,w) for m,w in f.items() if m.bit_count()>=k]
        if 1+k*sum(w for m,w in eligible)<1025:
            continue
        earlier,U = 0,1
        for t in bits(A):
            prev = rot(earlier,t,n)
            U += sum(w for m,w in eligible if not m&prev)
            earlier |= 1<<t
        if U>=1025:
            out.append((A,U))
    return out

def cross(x,y):
    a,b,c = x
    d,e,f = y
    return b*f-c*e,c*d-a*f,a*e-b*d

def eq_rank(E):
    if not E:
        return 0
    for y in E[1:]:
        c = cross(E[0],y)
        if any(c):
            return 3 if any(sum(a*b for a,b in zip(c,z)) for z in E) else 2
    return 1

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def sign(x):
    return x if x>(0,0,0) else tuple(-a for a in x)

def clique(pool,A,need):
    # Positive weights permit taking the entire class of the forced mask.
    need -= pool[A]
    if need<=0:
        return [A]
    items = sorted(((m,w) for m,w in pool.items() if m!=A),
                   key=lambda z:(-z[1],z[0]))
    N = len(items)
    adj = [sum(1<<j for j,(p,_) in enumerate(items) if i!=j and m&p)
           for i,(m,_) in enumerate(items)]
    def dfs(C,goal):
        if goal<=0:
            return []
        union,ub = [],0
        # Each color is a set of pairwise disjoint placement masks. Since
        # items are weight-descending, its first member is its heaviest.
        for i in bits(C):
            m,w = items[i]
            for j,u in enumerate(union):
                if not u&m:
                    union[j] |= m
                    break
            else:
                union.append(m)
                ub += w
                if ub>=goal:
                    break
        if ub<goal:
            return None
        i = min(bits(C),key=lambda j:((C&adj[j]).bit_count(),-items[j][1]))
        r = dfs(C&adj[i],goal-items[i][1])
        if r is not None:
            return [items[i][0]]+r
        return dfs(C^(1<<i),goal)
    r = dfs((1<<N)-1,need)
    return None if r is None else [A]+r

def verify_witness(n,D,A,chosen):
    blocks = [sum(1<<((x+t)%n) for x in D) for t in range(n)]
    chosen = set(chosen)
    holes = {0}
    for t in bits(A):
        H = blocks[t]
        while H:
            p = sum(1<<j for j,q in enumerate(blocks) if H&q==H)
            if p in chosen:
                holes.add(H)
            H = (H-1)&blocks[t]
    holes = sorted(holes)[:1025]
    assert len(holes)==1025
    for i,x in enumerate(holes):
        for y in holes[:i+1]:
            z = x|y
            assert any(q&z==z for q in blocks)
    print("VERIFIED WITNESS: n,D,1025 hole bitsets",n,D,holes,flush=True)
    raise SystemExit

def decide(n,D,stats):
    f = base_freq(n,D)
    anchors = live(n,f)
    assert anchors
    for A,U in anchors:
        k,earlier = A.bit_count(),0
        pool = Counter()
        for t in bits(A):
            for m,w in f.items():
                if m.bit_count()<k:
                    continue
                q = rot(m,(-t)%n,n)
                if not q&earlier:
                    pool[q] += w
            earlier |= 1<<t
        assert A in pool and sum(pool.values())==U-1
        stats["live minimum-anchor pools"] += 1
        while A in pool and sum(pool.values())>=1024:
            new = {m:w for m,w in pool.items()
                   if sum(v for p,v in pool.items() if m&p)>=1024}
            if len(new)==len(pool):
                stats["exact branch decisions"] += 1
                witness = clique(new,A,1024)
                if witness is not None:
                    verify_witness(n,D,A,witness)
                break
            pool = new
        else:
            stats["degree-pruned pools"] += 1

# Only these profiles had any live tuples above 32 in the exhaustive
# difference-geometry sweep. Independently reproduce their band totals;
# distinguish full W rank from lower ranks for each individual live tuple.
expected = {(6,3,1):(80,160,152), (6,2,2):(388,1196,1944),
            (5,3,2):(80,160,152)}

def sweep(L):
    X = [(j,int(i==1),int(i==2)) for i,l in enumerate(L) for j in range(l)]
    V = {sub(x,y) for x in X for y in X}
    W = {sub(v,z) for v in V for z in X}
    R = sorted({sign(sub(x,y)) for x,y in combinations(W,2)})
    groups = defaultdict(set)
    for x,y in combinations(V,2):
        p,q,r = sub(x,y)
        if (q,r)<(0,0):
            p,q,r = -p,-q,-r
        if q or r:
            groups[q,r].add(p)
    offsets = {d:sorted(v) for d,v in sorted(groups.items())}
    cap = 1+max(max(max(v)-min(v) for v in offsets.values()),
                max(abs(x[0]-y[0]) for x in V for y in V))
    assert cap<64 and len(offsets)<=9 and all(len(v)<64 for v in offsets.values())
    cache,seen = {},set()
    by_rank,unique_rank,stats = Counter(),Counter(),Counter()
    bands = [0,0,0]
    max_full_n,first_full = 0,None
    for n in range(33,190):
        a,b = np.indices((n,n),dtype=np.int32).reshape(2,-1)
        abg = np.gcd(a,b)
        residues = {d:(-d[0]*a-d[1]*b)%n for d in offsets}
        for s in range(1,n):
            if n%s or n//s<max(4,max(L)):
                continue
            keys = np.full(n*n,min(n//s,cap),dtype=np.uint64)
            for j,(d,v) in enumerate(offsets.items(),1):
                lut = np.zeros(n,dtype=np.uint64)
                for i,p in reversed(list(enumerate(v,1))):
                    lut[p*s%n] = i<<(6*j)
                keys |= lut[residues[d]]
            idx = np.flatnonzero(np.gcd(abg,s)==1) if s!=1 else np.arange(n*n)
            uniq,first = np.unique(keys[idx],return_index=True)
            active = []
            for key,rep in zip(uniq.tolist(),idx[first].tolist()):
                if key not in cache:
                    A,B = divmod(rep,n)
                    D = tuple((j*s+i*A+h*B)%n for j,i,h in X)
                    cache[key] = (len(set(D))==10 and
                                  sum((x+s)%n in D for x in D)==7 and
                                  bool(live(n,base_freq(n,D))))
                if cache[key]:
                    active.append(key)
            if not active:
                continue
            take = idx[np.isin(keys[idx],np.array(active,dtype=np.uint64))]
            bands[0 if n<=64 else 1 if n<=128 else 2] += len(take)
            for z in take.tolist():
                A,B = divmod(z,n)
                E = tuple(r for r in R if (r[0]*s+r[1]*A+r[2]*B)%n==0)
                k = eq_rank(E)
                by_rank[k] += 1
                if k==3:
                    max_full_n = max(max_full_n,n)
                    if first_full is None:
                        first_full = (n,s,A,B)
                if E in seen:
                    continue
                seen.add(E)
                unique_rank[k] += 1
                if k==3:
                    D = tuple((j*s+i*A+h*B)%n for j,i,h in X)
                    decide(n,D,stats)
    assert tuple(bands)==expected[L]
    print(L,"live tuples at orders 33..189 by band",bands,
          "by exact W rank",dict(by_rank),"distinct W strata by rank",dict(unique_rank),
          "largest full-rank live order",max_full_n,"first full-rank tuple",first_full,
          "full-rank threshold decisions",dict(stats),flush=True)

for L in expected:
    sweep(L)
```
