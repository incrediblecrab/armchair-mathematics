```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb
import sympy as sp

q = sp.symbols("q")
p1, p2, p3 = (1/(1-q**j) for j in (1, 2, 3))
print("specialized K =", sp.cancel((3*p1**4 + p2**2)*p3 - 4*p1**3*p2**2))

def partitions(n, lo=1):
    if not n:
        yield ()
    for i in range(lo, n+1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

parts = [a for n in range(8) for a in partitions(n)]
idx = {a:i for i,a in enumerate(parts)}
products = [
    [(j, idx[tuple(sorted(a+b))]) for j,b in enumerate(parts) if sum(a)+sum(b)<=7]
    for a in parts
]
unit = (1,) + (0,)*(len(parts)-1)

def mul(x,y):
    out = [0]*len(parts)
    for i,a in enumerate(x):
        if a:
            for j,k in products[i]:
                out[k] += a*y[j]
    return tuple(out)

@cache
def size(t):
    return 1 + sum(map(size,t))

@cache
def small_cut(t):
    par = []
    def visit(s,p):
        v = len(par)
        par.append(p)
        for child in s:
            visit(child,v)
    visit(t,-1)
    n = len(par)
    assert n <= 7
    out = [0]*len(parts)
    for mask in range(1<<(n-1)):
        mass, closed = [1]*n, []
        for i in range(n-1,0,-1):
            if mask & (1<<(i-1)):
                mass[par[i]] += mass[i]
            else:
                closed.append(mass[i])
        closed.append(mass[0])
        out[idx[tuple(sorted(closed))]] += (-1)**mask.bit_count()
    return tuple(out)

@cache
def complements(t):
    # Keep the root and make independent choices in its branches,
    # or exclude the entire fringe subtree rooted here.
    v = unit
    for b in t:
        v = mul(v,complements(b))
    if size(t)<=7:
        v = tuple(a+b for a,b in zip(v,small_cut(t)))
    return v

P = 998244353
inv = {a:[0]+[pow((1-pow(a,j,P))%P,-1,P) for j in range(1,29)]
       for a in (3,243)}

@cache
def stable(t,a):
    f = [0,1]
    for b in t:
        g,s = stable(b,a)
        h = [s] + [-x for x in g[1:]]
        new = [0]*(len(f)+len(h)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(h):
                new[i+j] += x*y
        f = [x%P for x in new]
    return tuple(f), sum(x*y for x,y in zip(f,inv[a]))%P

edges = {
    "path": ((0,4),(0,5),(0,1),(1,6),(1,2),(2,7),(2,3),(3,8),(3,9)),
    "claw": ((0,1),(1,4),(1,5),(0,2),(2,6),(2,7),(0,3),(3,8),(3,9))
}

def canonical(k,L):
    if k=="path":
        a,b,c,d,e,f,g,h,i = L
        a,b = sorted((a,b))
        h,i = sorted((h,i))
        return min((a,b,c,d,e,f,g,h,i),(h,i,g,f,e,d,c,a,b))
    arms = [(L[j],min(L[j+1:j+3]),max(L[j+1:j+3])) for j in (0,3,6)]
    return sum(sorted(arms),())

def rooted_at_centroid(k,L):
    adj = [[] for _ in range(1+sum(L))]
    v = 10
    for (x,y),d in zip(edges[k],L):
        for _ in range(d-1):
            adj[x].append(v)
            adj[v].append(x)
            x,v = v,v+1
        adj[x].append(y)
        adj[y].append(x)
    assert v==len(adj)
    def rooted(x,p):
        return tuple(sorted(rooted(y,x) for y in adj[x] if y!=p))
    x = 0
    while True:
        heavy = next((y for y in adj[x] if 2*size(rooted(y,x))>len(adj)),None)
        if heavy is None:
            return rooted(x,-1)
        x = heavy

seven = list(partitions(7))
terms = {(1,1,1,1,3):3, (2,2,3):1, (1,1,1,2,2):-4}
K = tuple(terms.get(b,0) for b in seven)
pivot = seven.index((2,2,3))
raw = Counter()
byorder = defaultdict(list)

for k in edges:
    seen = set()
    for L0 in product((1,2,3), repeat=9):
        n = 1+sum(L0)
        if n<21:
            continue
        raw[k,n] += 1
        L = canonical(k,L0)
        if L in seen:
            continue
        seen.add(L)
        t = rooted_at_centroid(k,L)
        assert size(t)==n
        v = complements(t)
        V = tuple((-1)**(n-8)*v[idx[b]] for b in seven)
        c = V[pivot]
        key = tuple(x-c*y for x,y in zip(V,K))
        byorder[n].append((k,L,V,c,key,stable(t,3)[1],stable(t,243)[1]))

print("n raw path claw rawV_classes quotient_classes equalV_pairs nonzeroK_pairs "
      "offKsupport_equal_but_pivot_diff full3_ties full3and243_ties")
examples = []
survivors = []
delta = 1
trade_checks = Counter()
for n,R in sorted(byorder.items()):
    Q,off,mod = defaultdict(list),defaultdict(Counter),defaultdict(list)
    vc = Counter(r[2] for r in R)
    for r in R:
        Q[r[4]].append(r)
        off[tuple(x for x,y in zip(r[2],K) if not y)][r[3]] += 1
        mod[r[5]].append(r)
    ties = lambda values: sum(comb(z,2) for z in values)
    ordinary = ties(vc.values())
    nonzero = ties(map(len,Q.values()))-ordinary
    almost = sum(comb(sum(cnt.values()),2)-ties(cnt.values()) for cnt in off.values())
    for group in Q.values():
        for u,v in combinations(group,2):
            c = u[3]-v[3]
            if not c:
                continue
            assert tuple(x-y for x,y in zip(u[2],v[2])) == tuple(c*y for y in K)
            trade_checks[abs(c),u[0],v[0]] += 1
            delta = delta*(u[6]-v[6])**2%P
            if len(examples)<5:
                examples.append((n,u[:2],v[:2],c,u[2],v[2],u[5:7],v[5:7]))
    both = 0
    for group in mod.values():
        for u,v in combinations(group,2):
            if u[6]==v[6]:
                both += 1
                survivors.append((n,u[:2],v[:2],u[5:7]))
    print(n, sum(raw[k,n] for k in edges), *(sum(r[0]==k for r in R) for k in edges),
          len(vc),len(Q),ordinary,nonzero,almost,ties(map(len,mod.values())),both)

print("partition order:",seven)
print("trade histogram (abs(c),first skeleton,second skeleton):",dict(trade_checks))
print("trade examples:",examples)
print("product of squared q=243 differences over nonzero trades mod",P,":",delta)
print("full modular survivors:",survivors)
```
