```python
from itertools import product
from collections import Counter

C = range(4)
I = range(5)
words = list(product(C, repeat=5))
def proper(p):
    return all(p[i] != p[i-1] for i in I)
def ren(p):
    order = list(dict.fromkeys(p))
    order += [c for c in C if c not in order]
    return {c:i for i,c in enumerate(order)}
def canon(p):
    d = ren(p)
    return tuple(d[c] for c in p)
def mask(cs):
    m = 0
    for c in cs:
        m |= 1 << c
    return m
def sat(m):
    return 15 if m.bit_count() >= 3 else m

P = sorted({canon(p) for p in words if proper(p)})
Q = [q for q in words if proper(q)]
def collar(k,r):
    a = r
    fs = []
    cross = [set() for _ in I]
    for j,n in enumerate(k):
        cross[j].add(a)
        for t in range(n):
            b = (a+1)%5
            fs.append((a,b,5+j))
            cross[j].add(b)
            a = b
        fs.append((a,5+j,5+(j+1)%5))
    assert a == r
    return fs,cross

fs,J = collar((3,0,0,2,0),2)
assert J == [{0,2,3,4},{0},{0},{0,1,2},{2}]
marks = [f for f in fs if sum(x<5 for x in f)==2]
N = [set() for _ in range(10+len(marks))]
def edge(a,b):
    N[a].add(b)
    N[b].add(a)
for a,b,c in fs:
    edge(a,b); edge(b,c); edge(c,a)
for t,f in enumerate(marks,10):
    for a in f:
        edge(a,t)
def passes(p):
    A = set(C)-{p[i] for i in J[0]}
    B = set(C)-{p[i] for i in J[3]}
    return proper(p) and any(a!=b for a in A for b in B)
def direct(p):
    for q in words:
        base = p+q
        sets = [{base[x] for x in f} for f in marks]
        if any(len(s)!=3 for s in sets):
            continue
        colors = base+tuple(next(iter(set(C)-s)) for s in sets)
        if all(len({colors[x] for x in ns}) >= min(3,len(ns)) for ns in N):
            return True
    return False

T = {p for p in P if passes(p)}
assert all(direct(p)==passes(p) for p in {canon(w) for w in words})
cap = [p for p in words if any(all(len({h,p[i-1],p[i]})==3 for i in I)
                                and len(set(p))>=3 for h in C)]
print("cap words, terminal hits:",len(cap),sum(map(passes,cap)))
print("cap by (singleton index, passes):",
      sorted(Counter((next(i for i in I if p.count(p[i])==1),passes(p)) for p in cap).items()))
print("accepted canonical proper words:",sorted(T))

# A positive witness on the unmarked skeleton survives ANY intermediate
# face mask if all intermediate triangles are rainbow. Only those witness
# colorings are propagated here; a failed test would require the exact DP.
seeds = {}
for marked in (False,True):
    s = set()
    for p in P:
        for h in set(C)-set(p):
            if len(set(p))<3:
                continue
            seen = tuple(15 if marked else sat(mask((h,p[i-1],p[(i+1)%5]))) for i in I)
            s.add((p,seen))
    seeds[marked] = frozenset(s)

def make_rows(k,r):
    _,cross = collar(k,r)
    inv = [[j for j in I if i in cross[j]] for i in I]
    rows = {p:[] for p in P}
    for p in P:
        allowed = [set(C)-{p[i] for i in ns} for ns in cross]
        for q in product(*allowed):
            if not proper(q):
                continue
            d = ren(q)
            qn = tuple(d[c] for c in q)
            oldadd = tuple(mask(q[j] for j in ns) for ns in inv)
            newseen = tuple(sat(mask(d[c] for c in
                            [q[j-1],q[(j+1)%5]]+[p[i] for i in cross[j]])) for j in I)
            rows[p].append((oldadd,(qn,newseen)))
    return rows

def step(s,rows):
    return frozenset(out for p,m in s for add,out in rows[p]
                     if all((a|b).bit_count()>=3 for a,b in zip(m,add)))

stats = {b:Counter() for b in seeds}
fail = []
special = []
for k in product(range(5),repeat=5):
    if sum(k)!=5:
        continue
    for r in I:
        rows = make_rows(k,r)
        for marked,s in seeds.items():
            prev = {}
            hits = []
            while s not in prev:
                prev[s] = len(hits)
                hits.append(len({p for p,m in s if p in T}))
                s = step(s,rows)
            cycle = (prev[s],len(hits)-prev[s])
            stats[marked][(min(hits),*cycle)] += 1
            if min(hits)==0:
                fail.append((k,r,marked,hits,cycle))
            if k==(1,0,0,2,2):
                special.append((r,marked,hits,cycle))
print("fixed collars: (#min terminal orbits, preperiod, period) -> #geometries")
for b,st in stats.items():
    print("marked cap" if b else "plain cap",sum(st.values()),sorted(st.items()))
print("OOOIIOIIOI geometry with all five input offsets:",special)
print("strong-witness misses:",len(fail),"first ten:",fail[:10])
```
