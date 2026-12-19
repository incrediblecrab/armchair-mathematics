```python
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from pysat.solvers import Minisat22

rng = Random(140403)
colors = range(4)

def edges(f):
    return tuple(combinations(sorted(f), 2))

def bits(s):
    return sum(1 << x for x in set(s))

def members(b):
    while b:
        x = b & -b
        yield x.bit_length() - 1
        b ^= x

def components(U, adj):
    while U:
        C = front = U & -U
        while front:
            ns = 0
            for v in members(front):
                ns |= adj[v]
            front = ns & U & ~C
            C |= front
        yield C
        U ^= C

def geometry(n):
    F = sorted([(0,1,2), (n-3,n-2,n-1)] +
               [(i,i+d,i+3) for i in range(n-3) for d in (1,2)])
    inc = defaultdict(list)
    for i,f in enumerate(F):
        for e in edges(f):
            inc[e].append(i)
    assert all(len(p) == 2 for p in inc.values())
    D = [set() for f in F]
    for i,j in inc.values():
        D[i].add(j)
        D[j].add(i)
    trips = []
    for c,f in enumerate(F):
        starts = sorted(D[c])
        arms = [(i,) for i in starts]
        chosen = {c,*starts}
        V = set().union(*(F[i] for i in chosen))
        if len(V) != 6 or any(len(D[i] & chosen) != 1 for i in starts):
            continue
        def extend(k, chosen, V):
            if k == 3:
                if len({len(a) for a in arms}) == 3:
                    trips.append((c,tuple(arms)))
                return
            extend(k+1,chosen,V)
            last = arms[k][-1]
            if len(arms[k]) < 4:
                for j in sorted(D[last] - chosen):
                    if D[j] & chosen == {last} and len(set(F[j]) - V) == 1:
                        old = arms[k]
                        arms[k] = old + (j,)
                        extend(k,chosen|{j},V.union(F[j]))
                        arms[k] = old
        extend(0,chosen,V)
    return F,inc,D,trips

def outer_walk(F,cut):
    cc = Counter(e for i in cut for e in edges(F[i]))
    A = defaultdict(list)
    for (a,b),m in cc.items():
        if m == 1:
            A[a].append(b)
            A[b].append(a)
    assert len(A) == len(cut)+2 and all(len(z)==2 for z in A.values())
    s = min(A)
    walk = [s,min(A[s])]
    while True:
        a,b = walk[-2:]
        w, = set(A[b]) - {a}
        if w == s:
            break
        assert w not in walk
        walk.append(w)
    assert len(walk)==len(A)
    return tuple(walk)

def frame_support(n, holes, marked, U, adj):
    cnf = []
    def x(v,c):
        return 1+4*v+c
    for v in range(n):
        cnf.append([x(v,c) for c in colors])
        cnf.extend([[-x(v,a),-x(v,b)] for a,b in combinations(colors,2)])
    neq = {e for f in marked for e in edges(f)}
    for h in holes:
        neq.update(tuple(sorted((h[i-1],h[i]))) for i in range(4))
    for a,b in neq:
        cnf.extend([[-x(a,c),-x(b,c)] for c in colors])
    cnf += [[x(holes[0][0],0)],[x(holes[0][1],1)]]
    for v in members(U):
        nb = tuple(members(adj[v]))
        t = min(len(nb),3)
        if t:
            for S in combinations(colors,t-1):
                cnf.append([x(w,c) for w in nb for c in colors if c not in S])
    eq = []
    for h in holes:
        for i in (0,1):
            a,b = h[i],h[i+2]
            z = 4*n+1+len(eq)
            eq.append(z)
            for c in colors:
                cnf.extend([[-z,-x(a,c),x(b,c)],[-x(a,c),-x(b,c),z]])
    out = set()
    with Minisat22(bootstrap_with=cnf) as sol:
        for p,q in product(range(4),repeat=2):
            signs = [not (j & b) for j in (p,q) for b in (2,1)]
            if not sol.solve(assumptions=[z if s else -z for z,s in zip(eq,signs)]):
                continue
            model = sol.get_model()
            phi = [next(c for c in colors if model[x(v,c)-1]>0) for v in range(n)]
            assert all(len({phi[v] for v in f})==3 for f in marked)
            assert all(len({phi[w] for w in members(adj[v])})>=min(3,adj[v].bit_count())
                       for v in members(U))
            for h,j in zip(holes,(p,q)):
                a,b,c,d = [phi[v] for v in h]
                assert a!=b and b!=c and c!=d and d!=a
                assert 2*(a!=c)+(b!=d)==j
            out.add((p,q))
    return out

# In the displayed rim order E, O, and O after a quarter-turn exclude
# D, C, and B respectively. Thus nine distinct rectangles cover all
# sixteen orientation/parity specifications.
def margins(support):
    return [sum(a!=i and b!=j for a,b in support) for i,j in product((3,2,1), repeat=2)]

bestkey = (100,100)
best = None
hist, sizes, orders, byn = Counter(), Counter(), Counter(), Counter()
correlated = total = 0
for n in range(16,25):
    F,inc,D,trips = geometry(n)
    tested_disks = 0
    for center,arms in rng.sample(trips,min(len(trips),72)):
        cut = {center}.union(*arms)
        outer = outer_walk(F,cut)
        rem = set(range(len(F))) - cut
        adj = [0]*n
        pool = []
        for (u,v),p in inc.items():
            i,j = p
            if i in rem or j in rem:
                adj[u] |= 1<<v
                adj[v] |= 1<<u
            if i not in rem or j not in rem:
                continue
            side = {k for k,arm in enumerate(arms) if (D[i]|D[j]).intersection(arm)}
            if not side:
                continue
            y, = set(F[i])-{u,v}
            z, = set(F[j])-{u,v}
            pool.append(((u,y,v,z),{i,j},side))
        assert n-sum(a.bit_count() for a in adj)//2+len(rem)==1
        pairs = [(p,q) for p,q in combinations(pool,2)
                 if p[1].isdisjoint(q[1]) and len(p[2]|q[2])>=2]
        rng.shuffle(pairs)
        chosen_pairs = 0
        for (h1,f1,_),(h2,f2,_) in pairs:
            holes = (h1,h2)
            R = bits(h1+h2)
            H = []
            for h in holes:
                vmask = 0
                for v in h:
                    vmask |= adj[v]
                H.append(vmask & ~R)
            def eligible(C):
                return C.bit_count()>=8 and C&H[0] and C&H[1]
            comps = [C for C in components(((1<<n)-1)^R,adj) if eligible(C)]
            if not comps:
                continue
            allowed = [F[i] for i in sorted(rem-f1-f2)]
            fm = [bits(f) for f in allowed]
            masks = set()
            for attempt in range(32):
                C = rng.choice(comps)
                k = rng.randint(8,min(12,C.bit_count()))
                seed = 1 << rng.choice(tuple(members(C)))
                while seed.bit_count()<k:
                    nbr = 0
                    for v in members(seed):
                        nbr |= adj[v]
                    seed |= 1<<rng.choice(tuple(members(nbr&C&~seed)))
                marked = tuple(f for f,b in zip(allowed,fm) if not b&seed)
                if marked in masks:
                    continue
                covered = R
                for f in marked:
                    covered |= bits(f)
                U = ((1<<n)-1)^covered
                good = [C for C in components(U,adj) if eligible(C)]
                if not good:
                    continue
                masks.add(marked)
                # The two deleted diagonals have only rim endpoints.
                assert all(not (U & bits((h[0],h[2]))) for h in holes)
                support = frame_support(n,holes,marked,U,adj)
                m = min(margins(support))
                hist[m] += 1
                sizes[len(support)] += 1
                byn[n] += 1
                orders[max(C.bit_count() for C in good)] += 1
                correlated += len(support)<len({a for a,b in support})*len({b for a,b in support})
                total += 1
                key = m,len(support)
                if key<bestkey:
                    bestkey = key
                    best = dict(n=n,center=F[center],arms=[[F[i] for i in arm] for arm in arms],
                                outer=outer,holes=holes,marked=marked,U=tuple(members(U)),
                                support=sorted("ABCD"[a]+"ABCD"[b] for a,b in support),
                                margins=margins(support))
                if m==0:
                    print("MISS",best,flush=True)
                    raise SystemExit
                if len(masks)==3:
                    break
            if masks:
                chosen_pairs += 1
                if chosen_pairs==4:
                    break
        tested_disks += chosen_pairs>0
    print("n, distinct-length tripods, sampled eligible disks, marked frames:",
          n,len(trips),tested_disks,byn[n],flush=True)
print("frames",total,"correlated",correlated,"min rectangle intersections",sorted(hist.items()),
      "joint support sizes",sorted(sizes.items()),"component orders",sorted(orders.items()))
print("smallest intersection example",best)
```
