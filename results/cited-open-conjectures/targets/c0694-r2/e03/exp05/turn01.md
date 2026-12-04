```python
from itertools import permutations, combinations
from collections import Counter, deque
from functools import lru_cache
from math import factorial
from fractions import Fraction

# Fix the ordered positions of 13,14,15,16 to be the last four.
# The proposed table must select 21 even S12/M12 cosets in this slice.
# Compute exact restrictions on those 21, before attempting slot assignment.
def parts(n, bound=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, n if bound is None else bound), 0, -1):
        for r in parts(n-a, a):
            yield (a,) + r

def content(p):
    return sum(a*(a-1)//2-i*a for i,a in enumerate(p))

zeros = [p for p in parts(16) if content(p) == 0]
def extends(p):
    return any(len(p) <= len(q) and all(a <= b for a,b in zip(p,q)) for q in zeros)

def perm(*cycs):
    p = list(range(12))
    for c in cycs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return bytes(p)

def tab(p):
    return p + bytes(range(12,256))

def inv(p):
    a = bytearray(12)
    for i,j in enumerate(p):
        a[j] = i
    return bytes(a)

I = bytes(range(12))
gens = [perm(tuple(range(1,12))), perm((3,7,11,8),(4,10,5,6)),
        perm((1,12),(2,11),(3,6),(4,8),(5,9),(7,10))]
G = [I]
seen = {I}
for h in G:
    for t in map(tab, gens):
        u = h.translate(t)
        if u not in seen:
            seen.add(u)
            G.append(u)
            assert len(G) <= 95040, "generator mismatch"
assert len(G) == 95040
norm = {h[:5]:tab(inv(h)) for h in G}
assert len(norm) == len(G)
def canon(w):
    return w.translate(norm[w[:5]])

def even(w):
    return sum(x>y for i,x in enumerate(w) for y in w[i+1:])%2 == 0

def shape(p):
    vis = 0
    s = []
    for i in range(12):
        if not (vis>>i)&1:
            a = 0
            j = i
            while not (vis>>j)&1:
                vis |= 1<<j
                j = p[j]
                a += 1
            s.append(a)
    return tuple(sorted(s, reverse=True))

# M12 left suborbits of right cosets, keeping both parities for sphere counts.
W = [I[:5]+bytes(t) for t in permutations(range(5,12))]
orb = {}
reps, sizes = [], []
for w in W:
    if w in orb:
        continue
    r = len(reps)
    reps.append(w)
    Q = [w]
    orb[w] = r
    for v in Q:
        vt = tab(v)
        for g in gens:
            u = canon(g.translate(vt))
            if u not in orb:
                orb[u] = r
                Q.append(u)
    sizes.append(len(Q))
E = [r for r,w in enumerate(reps) if even(w)]
O = [r for r,w in enumerate(reps) if not even(w)]
T = [perm((a,b)) for a,b in combinations(range(1,13),2)]
def neigh(w):
    wt = tab(w)
    return [canon(t.translate(wt)) for t in T]
forbidden = {orb[u] for v in neigh(I) for u in neigh(v) if u != I}

@lru_cache(None)
def char(p,s):
    if not s:
        return int(not p)
    k = s[0]
    b = tuple(a+len(p)-1-i for i,a in enumerate(p))
    ans = 0
    for x in b:
        y = x-k
        if y < 0 or y in b:
            continue
        z = sorted((set(b)-{x})|{y}, reverse=True)
        q = tuple(v for i,t in enumerate(z) if (v:=t-len(z)+1+i)>0)
        ans += (-1)**sum(y<t<x for t in b)*char(q,s[1:])
    return ans

types = Counter(map(shape,G))
assert sum(types.values()) == 95040 and all(h.count(1)<=4 for h in types if h!=(1,)*12)
absent = []
print("S16 zero-content shapes:",zeros)
print("S12 constituents with M12-fixed vectors: (shape,multiplicity,can survive in slice)")
for p in parts(12):
    n = sum(c*char(p,s) for s,c in types.items())
    assert n%len(G) == 0
    if n:
        print(p,n//len(G),extends(p))
        if not extends(p) and p not in [(12,),(1,)*12]:
            absent.append(p)
print("even suborbits (id,size,forbidden):",[(r,sizes[r],r in forbidden) for r in E])
print("odd suborbits:",[(r,sizes[r]) for r in O])

# x_r counts selected centers in even suborbit r around a selected identity.
# For each absent constituent, sum_r x_r * sum_{h in M12} chi(rep_r h)=0.
hist = {}
for r in E:
    rt = tab(reps[r])
    hist[r] = Counter(shape(h.translate(rt)) for h in G)
from math import gcd
from functools import reduce
eq = []
for p in absent:
    row = [sum(n*char(p,s) for s,n in hist[r].items()) for r in E]
    d = reduce(gcd,row,0)
    if d:
        row = tuple(v//d for v in row)
        if row not in eq:
            eq.append(row)
print("primitive character equations (columns in even-suborbit order):",eq)
B = [[Counter(orb[u] for u in neigh(reps[r]))[s] for r in E] for s in O]
print("odd-sphere capacities (coefficients,upper bound):",list(zip(B,[sizes[s] for s in O])))

# Exact bounded-composition search with interval pruning for each linear row.
active = [i for i,r in enumerate(E) if r not in forbidden and r!=orb[I]]
fixed = E.index(orb[I])
rows = eq + list(map(tuple,B))
targets = [-a[fixed] for a in eq]+[sizes[s]-a[fixed] for a,s in zip(B,O)]
lo = [min((a[i] for i in active[j:]),default=0) for j in range(len(active)+1) for a in []]
mn = [[min((a[i] for i in active[j:]),default=0) for a in rows] for j in range(len(active)+1)]
mx = [[max((a[i] for i in active[j:]),default=0) for a in rows] for j in range(len(active)+1)]
ans = 0
example = None
def scan(j,left,budget,vals):
    global ans,example
    if any(left*l>b or (k<len(eq) and left*m<b)
           for k,(b,l,m) in enumerate(zip(budget,mn[j],mx[j]))):
        return
    if j==len(active):
        if left==0:
            ans+=1
            if example is None:
                example=vals
        return
    i=active[j]
    for v in range(min(sizes[E[i]],left)+1):
        scan(j+1,left-v,[b-v*a[i] for b,a in zip(budget,rows)],vals+(v,))
print("active orbit IDs:",[E[i] for i in active],flush=True)
if len(active)<=10:
    scan(0,20,targets,())
    print("feasible local integer distributions:",ans,"first:",example)
else:
    print("deferred integer search; use the printed reduced system")
```
