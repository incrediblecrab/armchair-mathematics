```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter

# Bags: two K2's forming the proposed K4 center, three singleton bags
# x,y,z inducing P3, and one bag qK2. Vary EVERY other bag join.
P = list(combinations(range(6), 2))
bit = {e: 1 << i for i, e in enumerate(P)}
fixed = {(0, 1), (2, 3), (3, 4)}
free = [e for e in P if e not in fixed | {(2, 4)}]
def ix(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def representations(J):
    # Reconstruct actual labels, not just necessary recognition tests.
    F = ((1 << len(P)) - 1) ^ J
    cl = []
    for m in range(1, 64):
        pairs = sum(bit[e] for e in combinations(ix(m), 2))
        if not pairs & ~F:
            cl.append((m, pairs))
    maximal = [m for m, _ in cl if not any(m != t and m & t == m for t, _ in cl)]
    intervals = None
    for order in permutations(maximal):
        pos = [[i for i, m in enumerate(order) if m >> v & 1] for v in range(6)]
        if all(a[-1]-a[0]+1 == len(a) for a in pos):
            intervals = [(8*a[0]+v, 8*a[-1]+7) for v, a in enumerate(pos)]
            break
    def partition(rem, once, twice):
        if not rem:
            return []
        b = rem & -rem
        for m, p in cl:
            if p & b and not p & ~rem and not m & twice:
                tail = partition(rem ^ p, once | m, twice | (once & m))
                if tail is not None:
                    return [m] + tail
        return None
    cover = partition(F, 0, 0)
    pairs = None
    if cover is not None:
        pairs = [[i for i, m in enumerate(cover) if m >> v & 1] for v in range(6)]
        private = len(cover)
        for a in pairs:
            while len(a) < 2:
                a.append(private)
                private += 1
    return intervals, pairs

@lru_cache(None)
def layout(q):
    comps = (((0,1),), ((2,3),), ((4,),), ((5,),), ((6,),),
             tuple((7+2*i,8+2*i) for i in range(q)))
    bags = tuple(sum(1 << v for c in cs for v in c) for cs in comps)
    starts = tuple(sum(1 << c[0] for c in cs if len(c)==2) for cs in comps)
    return comps, bags, starts

@lru_cache(None)
def patterns(q, marks):
    # Four-subset representatives. Named components stay distinguishable;
    # all other K2 components in the same bag are interchangeable.
    choices = []
    for cs in layout(q)[0]:
        named = [c for c in cs if any(v in marks for v in c)]
        other = [c for c in cs if c not in named][:4]
        avail = [v for c in named+other for v in c]
        bysize = [[] for _ in range(5)]
        for k in range(min(4,len(avail))+1):
            seen = set()
            for a in combinations(avail,k):
                S = frozenset(a)
                sig = (tuple(v for c in named for v in c if v in S),
                       tuple(sorted(sum(v in S for v in c) for c in other)))
                if sig not in seen:
                    seen.add(sig)
                    bysize[k].append(a)
        choices.append(bysize)
    out = []
    def rec(i,left,a):
        if not left:
            out.append((*a, sum(1 << v for v in a)))
        elif i < 6:
            for k in range(left+1):
                for b in choices[i][k]:
                    rec(i+1,left-k,a+b)
    rec(0,4,())
    return out

class Host:
    def __init__(self,J,q,I,D):
        self.q = q
        cs, self.bags, self.starts = layout(q)
        self.A = [0]*(7+2*q)
        self.missing = []
        for i,j in P:
            if J & bit[i,j]:
                for v in ix(self.bags[i]):
                    self.A[v] |= self.bags[j]
                for v in ix(self.bags[j]):
                    self.A[v] |= self.bags[i]
            else:
                self.missing.append((cs[i][0][0], cs[j][0][0],
                                     self.bags[i].bit_count()*self.bags[j].bit_count()))
        for group in cs:
            for c in group:
                if len(c)==2:
                    a,b = c
                    self.A[a] |= 1 << b
                    self.A[b] |= 1 << a
        if q>=2:
            self.missing.append((7,9,2*q*(q-1)))
        self.edges = sum(a.bit_count() for a in self.A)//2
        if I is not None:
            order = sorted(range(6),key=lambda j:I[j][1])
            pred = [sum(I[h][1] < I[j][0] for h in order) for j in order]
            def pack(w):
                dp = [0]
                for j,p in zip(order,pred):
                    dp.append(max(dp[-1],w[j]+dp[p]))
                return dp[-1]
        else:
            # Enumerate maximal matchings of this six-edge label graph.
            match = []
            for m in range(64):
                ends = [v for i in ix(m) for v in D[i]]
                if len(ends)==len(set(ends)):
                    match.append(m)
            match = [tuple(ix(m)) for m in match
                     if not any(t!=m and t&m==m for t in match)]
            def pack(w):
                return max(sum(w[i] for i in M) for M in match)
        @lru_cache(None)
        def omega(W):
            w = []
            for b,t in zip(self.bags,self.starts):
                z = W & b
                w.append(int(bool(z)) + int(bool(z & (z>>1) & t)))
            return pack(w)
        self.omega = omega

    def L(self,edge=(),stop=None):
        A = self.A.copy()
        if edge:
            x,y = edge
            A[x] |= 1 << y
            A[y] |= 1 << x
        best = -1
        for a,b,c,d,S in patterns(self.q,edge):
            W = A[a]&A[b]&A[c]&A[d]
            if W.bit_count() < (stop if stop is not None else best+1):
                continue
            deg = [(A[v]&S).bit_count() for v in (a,b,c,d)]
            # On four vertices: >=4 edges, or degree sequence 1,1,2,2.
            if sum(deg)<8 and sorted(deg)!=[1,1,2,2]:
                continue
            h = self.omega(W)
            if edge and W>>x&1 and W>>y&1:
                h = max(h,2+self.omega(W & self.A[x] & self.A[y]))
            best = max(best,h)
            if stop is not None and best>=stop:
                break
        return best

J0 = sum(bit[e] for e in fixed) + sum(bit[i,j] for i in (0,1) for j in (2,3,4,5))
for closed in (False,True):
    J = J0 | (bit[2,4] if closed else 0)
    I,D = representations(J)
    g = Host(J,1,I,D)
    hist = Counter()
    for x,y,mult in g.missing:
        hist[g.L((x,y))] += mult
    print("control", "triangle" if closed else "P3", "q=1",
          "edges,bound,L,post-L histogram:",g.edges,30,g.L(),dict(hist),flush=True)

models = Counter()
rows = {q:Counter() for q in range(1,8)}
best_repair = None
for mask in range(1 << len(free)):
    J = sum(bit[e] for e in fixed) | sum(bit[e] for i,e in enumerate(free) if mask>>i&1)
    I,D = representations(J)
    models[bool(I),bool(D)] += 1
    if I is None and D is None:
        continue
    for q,r in rows.items():
        g = Host(J,q,I,D)
        delta = g.edges-(21+9*q)
        qbudget = q
        if delta>=0:
            # At q>=7 all insertion/path/center patterns have stabilized:
            # <=2 marked components + <=4 path components + <=1 center component.
            slope = 1+2*sum(g.bags[i].bit_count() for i in range(5)
                            if J & bit[i,5])-9
            if q!=7 or slope>=0:
                continue
            qbudget += delta//(-slope)+1
        r["strict"] += 1
        if g.L(stop=4)>=4:
            continue
        r["free"] += 1
        if g.L((4,6),stop=4)<4:
            continue
        r["closing_repaired"] += 1
        bad = [(x,y,m) for x,y,m in g.missing
               if (x,y)!=(4,6) and g.L((x,y),stop=4)<4]
        if qbudget==q:
            score = sum(m for _,_,m in bad)
            if best_repair is None or score < best_repair[0]:
                best_repair=(score,q,J,g.edges,[(x,y,m) for x,y,m in bad],
                             g.L(),g.L((4,6)),I,D)
        if not bad:
            r["saturated"] += 1
            print("CANDIDATE",qbudget,[e for e in P if J & bit[e]],I,D,flush=True)
print("role masks by (interval,pair) membership:",dict(models))
for q,r in rows.items():
    print("q",q if q<7 else ">=7",dict(r))
print("closest strict closing repair: (bad multiplicity,q,J,edges,bad orbits,L,Lclosed,intervals,pairs)",
      best_repair)
```
