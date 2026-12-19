```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache

C = tuple(range(6))
A = tuple(range(6,17))
B = tuple(range(17,32))
cycle = ["a1","b2","a3","b1","a2","b3"]
labels = cycle + [a+b for a,b in combinations("ab12345",2) if a+b not in cycle]
name = dict(zip(C+B,labels))
g = [0]*32
def add(i,j):
    g[i] |= 1<<j
    g[j] |= 1<<i
for i in C:
    add(i,(i+1)%6)
for i,m in zip(A,(42,82,100,73,896,1590,1307,1197,9298,5220,3145)):
    for j in range(i):
        if m>>j & 1:
            add(i,j)
for i,j in combinations(C+B,2):
    if set(name[i]).isdisjoint(name[j]):
        add(i,j)

# Each projected forbidden pattern retains an explicit ordered induced path.
pairs = tuple(combinations(range(5),2))
templates = defaultdict(dict)
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    e = {tuple(sorted(a)) for a in zip(p,p[1:])}
    h = sum(1<<k for k,ij in enumerate(pairs) if ij in e)
    m = sum(1<<i for i in range(5) if (i,5) in e)
    templates[h][m] = p
assert sum(map(len,templates.values())) == 360

@lru_cache(None)
def rules(x):
    opp = B if x in A else A
    r = {}
    for s in combinations(C+opp,5):
        h = sum(((g[s[i]]>>s[j])&1)<<k for k,(i,j) in enumerate(pairs))
        for m,p in templates.get(h,{}).items():
            if any(((g[x]>>v)^(m>>i))&1 for i,v in enumerate(s) if v in C):
                continue
            d = sum(1<<opp.index(v) for v in s if v not in C)
            b = sum(1<<opp.index(v) for i,v in enumerate(s) if v not in C and m>>i&1)
            t = s+(x,)
            r.setdefault((d,b),tuple(t[i] for i in p))
    return r

@lru_cache(None)
def domain(x):
    opp = B if x in A else A
    n = len(opp)
    full = (1<<(1<<n))-1
    ones = [(full//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    valid = full
    for d,b in rules(x):
        block = full
        while d:
            lo = d&-d
            d ^= lo
            z = ones[lo.bit_length()-1]
            block &= z if b&lo else ~z
        valid &= ~block
    return valid,ones

def count(x,pins):
    opp = B if x in A else A
    ok,ones = domain(x)
    for v,val in pins.items():
        bit = ones[opp.index(v)]
        ok &= bit if val else ~bit
    return ok.bit_count()

T = (17,22,29)
U = (0,5,13)
def covered(t):
    m = 0
    for i in t:
        m |= g[i]|1<<i
    return m
assert all(covered(T)>>v&1 for v in C+B)
assert all(covered(U)>>v&1 for v in C+A)
print("possible II-triple witnesses:",[(v,name[v]) for v in B if not covered(U)>>v&1])
miss = dict.fromkeys(T,0)
print("row, cycle mask, total, missing T:",
      [(w,g[w]&63,count(w,{}),count(w,miss)) for w in A])
p = [count(10,miss|{23:b}) for b in (0,1)]
q = [count(23,{13:0,10:b}) for b in (0,1)]
print("10--23 absent/present counts: row 10 missing T:",p,"column 23 missing 13:",q)
print("column ab counts when 6--ab is present (10--ab,13--ab):",
      {(b,c):count(17,{6:1,10:b,13:c}) for b in (0,1) for c in (0,1)})
assert all(not (i and j) for i,j in zip(p,q)) and sum(p) and sum(q)

# Seek short, human-checkable case trees for each empty local domain.
# Each leaf is verified directly from the two fixed seeds and its branch bits.
def proof(x,pins):
    assert count(x,pins) == 0
    opp = B if x in A else A
    d0 = sum(1<<opp.index(v) for v in pins)
    b0 = sum(1<<opp.index(v) for v in pins if pins[v])
    r = {}
    for (d,b),path in rules(x).items():
        if not (b^b0)&d&d0:
            r.setdefault((d&~d0,b&~d0),path)
    def submasks(m):
        t = m
        while True:
            yield t
            if not t:
                break
            t = (t-1)&m
    @lru_cache(None)
    def tree(mask,ones,left):
        for d in submasks(mask):
            path = r.get((d,ones&d))
            if path is not None:
                for i,j in combinations(range(6),2):
                    a,b = path[i],path[j]
                    if x in (a,b) and (b if a==x else a) in opp:
                        v = b if a==x else a
                        bit = 1<<opp.index(v)
                        assert (d0|mask)&bit
                        edge = bool((b0|ones)&bit)
                    else:
                        edge = bool(g[a]>>b & 1)
                    assert edge == (j == i+1)
                return 1, path
        if not left:
            return None
        best = None
        for i,v in enumerate(opp):
            bit = 1<<i
            if (mask|d0)&bit:
                continue
            a = tree(mask|bit,ones,left-1)
            if a is None:
                continue
            b = tree(mask|bit,ones|bit,left-1)
            if b is None:
                continue
            size = a[0]+b[0]
            if best is None or size < best[0]:
                best = (size,(v,a[1],b[1]))
                if size == 2:
                    break
        return best
    for depth in range(5):
        t = tree(0,0,depth)
        if t:
            return depth,t[0],t[1]
    return "depth > 4",None,None

classes = defaultdict(list)
for w in A:
    if w != 10:
        classes[g[w]&63].append(w)
print("tree format: (queried neighbor, absent subtree, present subtree); six-tuples are paths")
for ws in classes.values():
    print("II rows",ws,"representative",ws[0],"missing T:",proof(ws[0],miss),flush=True)
print("column ab, forced edge and missing 10,13:",proof(17,{6:1,10:0,13:0}))
for bit in (0,1):
    if not p[bit]:
        print("row 10 missing T, 10--23 =",bit,proof(10,miss|{23:bit}))
    if not q[bit]:
        print("column 23 missing 13, 10--23 =",bit,proof(23,{13:0,10:bit}))
```
