```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd
from random import Random

# Decide only whether the surplus can be positive. Computing the exact
# singleton-free runner-up is unnecessary and can be much more expensive.
s = 6
pairs = list(combinations_with_replacement(range(s), 2))
triples = list(combinations_with_replacement(range(s), 3))
rows = [(*p,*q) for p,q in combinations(pairs,2) if set(p).isdisjoint(q)]
ri = {r:i for i,r in enumerate(rows)}
def image(r,p):
    i,j,k,h = (p[x] for x in r)
    a,b = sorted((tuple(sorted((i,j))),tuple(sorted((k,h)))))
    return 1 << ri[(*a,*b)]
images = [[image(r,p) for r in rows] for p in permutations(range(s))]

def key(n,C):
    return sum(1<<i for i,(a,b,c,d) in enumerate(rows)
               if (C[a]+C[b]-C[c]-C[d])%n == 0)

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def coarse(n,C):
    diff = {v:1<<i for i,v in enumerate(sorted({(x-y)%n for x in C for y in C}))}
    subs = []
    for c in C:
        a = [0]
        for x in C:
            bit = diff[(x-c)%n]
            a += [v|bit for v in a]
        subs.append(a)
    roots = []
    for h in range(1,64):
        H = subs[(h & -h).bit_length()-1][h]
        js = [j for j,a in enumerate(subs) if H & ~a[-1] == 0]
        if len(js) >= 2:
            roots.append((h,js))
    A = [[{0} for _ in range(7)] for _ in C]
    for j in range(6):
        for h,_ in roots:
            A[j][h.bit_count()].add(subs[j][h])
        for k in range(1,7):
            A[j][k].update(A[j][k-1])
    return max((len(set.union(*(A[j][h.bit_count()] for j in js)))
                for h,js in roots),default=1)

@lru_cache(None)
def xtable(d):
    f = (1 << (1<<d))-1
    return f, [[(1<<j, f//((1<<(1<<j))+1)) for j in bits(x)] for x in range(1<<d)]

def certificate(n,C,tries=80):
    # A row code on B, or the dual of a row code on C, partitions the
    # cube into 2^b-element cells whose distinct members are incompatible.
    W = tuple(sorted(C if n >= 12 else set(range(n))-set(C)))
    d = len(W)
    if d == 0:
        return True
    full,swaps = xtable(d)
    windows = [tuple((i+t)%n for i in W) for t in range(n)]
    inc = [[] for _ in range(n)]
    for t,w in enumerate(windows):
        for i in w:
            inc[i].append(t)
    fixed = dict(zip(W,range(d)))
    free = [i for i in range(n) if i not in fixed]
    init = []
    for w in windows:
        h = 1
        for i in w:
            if i in fixed:
                h |= h << (1<<fixed[i])
        init.append(h)
    rng = Random(n + sum(1<<i for i in C))
    for _ in range(tries):
        spans = init.copy()
        col = [0]*n
        for i,j in fixed.items():
            col[i] = 1<<j
        order = free.copy()
        rng.shuffle(order)
        for i in order:
            z = 0
            for t in inc[i]:
                z |= spans[t]
            z ^= full
            if not z:
                break
            j = rng.randrange(z.bit_count())
            for _ in range(j):
                z &= z-1
            x = (z & -z).bit_length()-1
            col[i] = x
            for t in inc[i]:
                h = spans[t]
                for k,lo in swaps[x]:
                    h = ((h&lo)<<k) | ((h>>k)&lo)
                spans[t] |= h
        else:
            for w in windows:
                sums = {0}
                for i in w:
                    sums |= {p^col[i] for p in sums}
                assert len(sums) == 1<<d
            return True
    return False

pair_status = {}
pair_pass = set()
counts = Counter()
unresolved = []
def safe(n,C):
    if n <= 22 and 4 <= min(6,n-6):
        counts["turns1+2"] += 1
        return True
    if certificate(n,C):
        counts["new_checked_rank_certificates"] += 1
        return True
    return False

def finite(n,C):
    k = key(n,C)
    if k not in pair_status:
        good = coarse(n,C) > 64
        ix = tuple(bits(k))
        for p in images:
            pair_status[sum(p[i] for i in ix)] = good
        if good:
            pair_pass.add(k)
    if pair_status[k]:
        counts["finite_passing_realizations"] += 1
        if not safe(n,C):
            unresolved.append(("finite",n,C))

for n in range(6,33):
    visited = set()
    units = [a for a in range(1,n) if gcd(n,a)==1]
    for x in combinations(range(1,n),5):
        C = (0,)+x
        if C in visited or gcd(n,*x)!=1:
            continue
        visited.update(tuple(sorted(a*(j-i)%n for j in C)) for i in C for a in units)
        counts["finite_affine_reps"] += 1
        finite(n,C)
    if n in (12,22,27,32):
        print("through",n,dict(counts),"passing_types",len(pair_pass),
              "unresolved",unresolved[:8],flush=True)

seeds = [
    (514,(0,257,288,226,483,31)),
    (1028,(0,514,771,257,352,866)),
    (1028,(0,514,771,257,828,57)),
    (514,(0,257,40,474,217,434)),
    (257,(0,205,52,153,104,101)),
    (257,(0,113,144,226,31,195)),
    (771,(0,514,257,507,764,250)),
]
def bez(a,b):
    if not b:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

def components(k):
    A = [tuple(int(i==j) for i in range(6)) for j in range(1,6)]
    D,Fs = 1,[(0,)*6]
    for r in bits(k):
        a,b,c,d = rows[r]
        def ev(X):
            return X[a]+X[b]-X[c]-X[d]
        if not any(map(ev,A)):
            continue
        for j in range(1,len(A)):
            u,v = ev(A[0]),ev(A[j])
            if not v:
                continue
            g,h,l = bez(u,v)
            X,Y = A[0],A[j]
            A[0] = tuple(h*x+l*y for x,y in zip(X,Y))
            A[j] = tuple((-v//g)*x+(u//g)*y for x,y in zip(X,Y))
        X = A.pop(0)
        if ev(X) < 0:
            X = tuple(-x for x in X)
        g = ev(X)
        Fs = {tuple((g*f+(j*D-ev(F))*x)%(g*D) for f,x in zip(F,X))
              for F in Fs for j in range(g)}
        D *= g
    assert len(A)==1
    return A[0],D,Fs

for n,C in seeds:
    k = key(n,C)
    assert coarse(n,C)>64
    X,D,Fs = components(k)
    vals = [sum(X[i] for i in t) for t in triples]
    ks = {abs(a-b) for a,b in combinations(vals,2) if a!=b}
    assert D*max(ks)<=48
    # At exceptional y there is k*D*y=0; at generic y, 1/53 suffices.
    # Include additional small denominators so the generic signature
    # can use the smallest available representative, rather than a large
    # artificial order. Group ONLY by identical labeled triple equality
    # patterns, which determine every anchored compatibility test.
    den = {D*v for v in ks} | set(range(1,54))
    params = {(j//gcd(j,q),q//gcd(j,q)) for q in den for j in range(q)}
    small = {}
    for F in Fs:
        for j,q in params:
            N = D*q
            Y = tuple((q*f+D*j*x)%N for f,x in zip(F,X))
            g = gcd(N,*Y)
            N,Y = N//g,tuple(t//g for t in Y)
            if len(set(Y))!=6 or key(N,Y)!=k:
                continue
            lab = {}
            sig = bytes(lab.setdefault((Y[a]+Y[b]+Y[c])%N,len(lab)) for a,b,c in triples)
            rep = (N,Y)
            if sig not in small or rep < small[sig]:
                small[sig] = rep
    assert small
    dist = Counter(N for N,Y in small.values())
    missed = []
    for N,Y in small.values():
        if not safe(N,Y):
            missed.append((N,Y))
            unresolved.append(("rank4",N,Y))
    print("rank4 seed",C,"offset_den",D,"labeled_ternary_types",len(small),
          "smallest_orders",sorted(dist.items()),"unresolved",missed,flush=True)

print("finite_passing_pair_types",len(pair_pass),"tested",dict(counts),
      "unresolved",unresolved,
      "ALL_ORDERS_c6_OPT_SURPLUS_ZERO" if not unresolved else "NEED_MASK_SEARCH",
      flush=True)
```
