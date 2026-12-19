```python
from itertools import combinations, product
from math import prod
from collections import Counter

A = range(6)
D = tuple((a,b) for a,b in combinations(A,2) if b-a not in (1,5))
P = tuple(combinations(range(9),2))
shift = {p:2*j for j,p in enumerate(P)}
def modes(i,j):
    d,e = D[i],D[j]
    a,b = d[1]-d[0]==3,e[1]-e[0]==3
    if a and b: return (0,1,2,3)
    meet = not set(d).isdisjoint(e)
    if a!=b: return (0,3) if meet else (3,)
    opp = tuple(sorted((v+3)%6 for v in d))==e
    return (0,) if meet or opp else (3,)

sym = [tuple(D.index(tuple(sorted(((a*s+t)%6,(b*s+t)%6)))) for a,b in D)
       for s in (1,-1) for t in A]
nodes = [tuple(j for j in range(9) if M>>j&1) for M in range(512)]
edges = [tuple(combinations(I,2)) for I in nodes]
keep = [sum(3<<shift[p] for p in ps) for ps in edges]
even = sum(1<<i for i in shift.values())
def mixed(code):
    return (code^(code>>1)) & even

def full_support_path(I,code,w):
    # All proper fibre subtemplates have already passed at this width.
    # A new obstruction must therefore visit every fibre of I.
    ps = tuple(combinations(I,2))
    cfg = {p:(code>>shift[p])&3 for p in ps}
    split = {v for p,m in cfg.items() if m in (1,2) for v in p}
    F = {}
    kind = [0]*6
    label = [-1]*6
    masks = []
    for h,v in enumerate(I):
        size = w if v in split else 1
        f = range(len(kind),len(kind)+size)
        F[v] = f
        masks.append(sum(1<<x for x in f))
        kind.extend([1<<h]*size)
        label.extend(range(size) if v in split else [-1])
    N = [0]*len(kind)
    def edge(a,b):
        N[a] |= 1<<b
        N[b] |= 1<<a
    for a in A: edge(a,(a+1)%6)
    for i,f in F.items():
        a,b = D[i]
        for x in f: edge(x,a); edge(x,b)
        for x,y in combinations(f,2): edge(x,y)
    for (i,j),m in cfg.items():
        if m:
            for a,x in enumerate(F[i]):
                for b,y in enumerate(F[j]):
                    if m & (1 if a==b else 2): edge(x,y)
    full = (1<<len(N))-1
    allowed = [sum(1<<v for v,l in enumerate(label) if l<=k) for k in range(w+1)]
    groups = [0]
    for mask in masks: groups += [x|mask for x in groups]
    need0 = len(groups)-1
    def dfs(v,U,need,depth,k):
        nxt = N[v] & U & allowed[k]
        if need.bit_count()==6-depth:
            nxt &= groups[need]
        if depth==5: return bool(nxt)
        left = U & ~N[v]
        while nxt:
            b = nxt & -nxt
            nxt ^= b
            z = b.bit_length()-1
            if dfs(z,left,need & ~kind[z],depth+1,max(k,label[z]+1)):
                return True
        return False
    return any(dfs(v,full^(1<<v),need0 & ~kind[v],1,label[v]+1)
               for v in range(len(N)) if label[v]<=0 and (len(I)<6 or kind[v]))

# table[M][code] is the largest width in 2..6 passing the P6 test.
# Width 1 is represented uniquely by the uniform (0/3) assignments.
table = {0:{0:6}}
representatives = []
for m in range(1,10):
    for M,I in enumerate(nodes):
        if len(I)!=m or M in table: continue
        representatives.append(M)
        subs = [M^(1<<j) for j in I]
        def extendcost(j):
            return len(table[M^(1<<j)])*prod(len(modes(*p)) for p in edges[M] if j in p)
        j = min(I,key=extendcost)
        V = M^(1<<j)
        pairs = [p for p in edges[M] if j in p]
        additions = [sum(t) for t in product(*[tuple(a<<shift[p] for a in modes(*p))
                                               for p in pairs])]
        T = {}
        for old,oldcap in table[V].items():
            for delta in additions:
                code = old|delta
                cap = oldcap
                for H in subs:
                    cap = min(cap,table[H].get(code & keep[H],0))
                    if not cap: break
                if not cap: continue
                if 3<=m<=6:
                    if not mixed(code):
                        if full_support_path(I,code,1): continue
                    elif full_support_path(I,code,cap):
                        lo,hi = 1,cap
                        while hi-lo>1:
                            mid = (lo+hi)//2
                            if full_support_path(I,code,mid): hi = mid
                            else: lo = mid
                        if lo==1: continue
                        cap = lo
                T[code] = cap
        table[M] = T
        for perm in sym:
            H = sum(1<<perm[j] for j in I)
            if H in table: continue
            mapping = [(shift[p],shift[tuple(sorted((perm[p[0]],perm[p[1]])))]) for p in edges[M]]
            table[H] = {sum(((c>>a)&3)<<b for a,b in mapping):cap for c,cap in T.items()}
    row = []
    for w in range(1,7):
        row.append(sum(1 for M,T in table.items() if len(nodes[M])==m
                       for c,cap in T.items() if (not mixed(c) if w==1 else cap>=w)))
    print("fibres",m,"P6-free labelled templates, widths 1..6:",row,flush=True)
assert len(table)==512 and len(representatives)==73
print("total including bare C6:",
      [sum(1 for T in table.values() for c,cap in T.items()
           if (not mixed(c) if w==1 else cap>=w)) for w in range(1,7)])
print("maximal passing width distribution on width>=2 codes:",
      dict(Counter(cap for T in table.values() for cap in T.values())))

# Look for a single two-cop strategy on a set of surviving templates.
# A cop may use only always-complete joins; robber may use any possible join.
# Every resulting win is valid for all widths and all templates in that set.
def typewin(I,domain):
    n = 6+len(I)
    lo = [1<<v for v in range(n)]
    hi = lo.copy()
    def add(L,x,y):
        L[x] |= 1<<y
        L[y] |= 1<<x
    for L in (lo,hi):
        for v in A: add(L,v,(v+1)%6)
        for k,i in enumerate(I):
            for a in D[i]: add(L,a,6+k)
    for (a,b),vals in zip(combinations(range(len(I)),2),domain):
        if vals=={3}: add(lo,6+a,6+b)
        if vals!={0}: add(hi,6+a,6+b)
    bit = [1<<r for r in range(n)]
    nb = [[j for j in range(n) if x>>j&1] for x in lo]
    full = (1<<n)-1
    W = [[a|b for b in lo] for a in lo]
    t = 1
    while not any(full in row for row in W):
        lookup = {s:sum(bit[r] for r in range(n) if hi[r]&~s==0)
                  for row in W for s in row}
        B = [[lookup[s] for s in row] for row in W]
        X = [[0]*n for _ in range(n)]
        Y = [row.copy() for row in W]
        for i in range(n):
            for j in range(n):
                for a in nb[i]: X[i][j] |= B[a][j]
        for i in range(n):
            for j in range(n):
                for b in nb[j]: Y[i][j] |= X[i][b]
        if Y==W: return 0
        W = Y
        t += 1
    return t

leaves = Counter()
unresolved = Counter()
example = {}
def bound(M,C):
    I = nodes[M]
    ps = edges[M]
    domain = [{(c>>shift[p])&3 for c in C} for p in ps]
    t = typewin(I,domain)
    if t:
        leaves[t] += len(C)
        return
    opts = [p for p,vals in zip(ps,domain) if len(vals)>1]
    if not opts:
        unresolved[len(I)] += len(C)
        example.setdefault(len(I),(tuple(D[v] for v in I),tuple(next(iter(d)) for d in domain)))
        return
    def score(p):
        freq = Counter((c>>shift[p])&3 for c in C)
        # Prefer branching on ambiguity involving diameters.
        return (sum(D[v][1]-D[v][0]==3 for v in p),-max(freq.values()))
    p = max(opts,key=score)
    buckets = {}
    for c in C:
        buckets.setdefault((c>>shift[p])&3,[]).append(c)
    for L in buckets.values(): bound(M,L)

for M in [0]+representatives:
    if table[M]: bound(M,list(table[M]))
print("on subset representatives, P6-free mode assignments certified 2-cop by turn bound:",dict(leaves))
print("not certified by the conservative 2-cop type game:",dict(unresolved),"first examples",example)
```
