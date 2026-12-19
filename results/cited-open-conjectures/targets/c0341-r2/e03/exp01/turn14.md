```python
import itertools as it
from collections import Counter, defaultdict, deque
from functools import cache

# All chain lengths: compute exact maximum-set boundary restrictions, including
# the stronger condition that EVERY exposable heptagon simultaneously has three
# selected vertices. Square states remember the entire independent set on the
# last square, including subdivisions. The two score vectors share one offset.
def bits(m, p):
    return tuple((m >> v) & 1 for v in p)

def make_square(y):
    L,R = (0,1),(2,3)
    path,edges = {},[]
    n = 4
    for i,j in it.product(range(2),repeat=2):
        mid = ()
        if y and (i^j)==y-1:
            mid = (n,n+1)
            n += 2
        p = (L[i],)+mid+(R[j],)
        path[i,j] = p
        edges.extend(zip(p,p[1:]))
    lp = [path[0,j]+path[1,j][::-1][1:] for j in range(2)]
    rp = [path[i,0][::-1]+path[i,1][1:] for i in range(2)]
    return [(m.bit_count(),tuple(bits(m,p) for p in lp),tuple(bits(m,p) for p in rp))
            for m in range(1<<n) if all(not ((m>>v)&(m>>w)&1) for v,w in edges)]

square = [make_square(y) for y in range(3)]
@cache
def middle(d,x,y):
    # All choices on a d-edge path, excluding its two stored endpoints.
    out = []
    for p in it.product((0,1),repeat=d-1):
        a = (x,)+p+(y,)
        if not any(i*j for i,j in zip(a,a[1:])):
            out.append(p)
    return tuple(out)

def masks(words):
    assert all(len(w)==7 for w in words)
    return tuple(sum(x<<i for i,x in enumerate(w)) for w in words)

@cache
def cap(y,side):
    res = []
    for v in middle(3 if y else 5, side[0][-1], side[0][0]):
        res.append((sum(v),masks([p+v for p in side])))
    return tuple(res)

@cache
def join(y,z,side,other):
    if side[0][0] != other[0][0]:
        return ()
    res = []
    for v in middle(1 if y or z else 3,side[0][-1],other[0][-1]):
        rs = masks([a+v+b[:0:-1] for a,b in it.product(side,other)])
        # Subtract the common terminal counted by both square configurations.
        res.append((sum(v)-side[0][0],rs))
    return tuple(res)

def sat(ms):
    return all(m.bit_count()==3 for m in ms)

def mx(vals):
    return max(vals,default=None)

def init(y):
    plain,all3 = [],[]
    for w,l,r in square[y]:
        options = cap(y,l)
        plain.append(mx(w+s-2 for s,ms in options))
        all3.append(mx(w+s-2 for s,ms in options if sat(ms)))
    return y,tuple(plain),tuple(all3)

@cache
def trans(y,z):
    return [[join(y,z,r,l) for _,_,r in square[y]] for _,l,_ in square[z]]

def advance(st,z):
    y,A,B = st
    aa,bb = [],[]
    for (w,_,_),row in zip(square[z],trans(y,z)):
        aa.append(mx(a+s+w-2 for a,opts in zip(A,row) if a is not None for s,ms in opts))
        bb.append(mx(b+s+w-2 for b,opts in zip(B,row) if b is not None
                     for s,ms in opts if sat(ms)))
    return z,tuple(aa),tuple(bb)

q = deque((init(y),1) for y in range(3))
seen = {s for s,_ in q}
ntrans = 0
ended = Counter()
while q:
    st,t = q.popleft()
    y,A,B = st
    val = mx(a+s for a,(_,_,r) in zip(A,square[y]) if a is not None
             for s,ms in cap(y,r))
    v3 = mx(b+s for b,(_,_,r) in zip(B,square[y]) if b is not None
            for s,ms in cap(y,r) if sat(ms))
    ended[val,v3] += 1
    assert val==3
    for z in range(3):
        if not (y and z):
            ns = advance(st,z)
            ntrans += 1
            if ns not in seen:
                seen.add(ns)
                q.append((ns,t+1))
    if len(seen)>1000:
        raise RuntimeError("paired state library not closed within cutoff")
print("square configurations per type, reachable paired score states, transitions, "
      "completed (plain alpha-2t, all-heptagons-saturated alpha-2t):",
      list(map(len,square)),len(seen),ntrans,dict(ended),flush=True)

# For any specified cap or join site, combine exact arbitrary-length contexts
# on each side. Compare every 7-bit boundary pattern with the global optimum.
# The same computation also finds which patterns are realized with all other
# heptagons saturated. A label 0,1,2 marks plain maximum, saturated maximum,
# or neither only through the explicit score comparison below.
bytype = defaultdict(list)
for st in seen:
    bytype[st[0]].append(st)
full = {m for m in range(128) if m.bit_count()==3 and
        all(not (m>>j & m>>((j+1)%7) & 1) for j in range(7))}
P = [tuple((a+s*j)%7 for j in range(7)) for s in (1,-1) for a in range(7)]
def moved(p,m):
    return sum(((m>>v)&1)<<i for i,v in enumerate(p))

univ = [set(range(128)),set(range(128))]
hist = Counter()
total = Counter()
def collect(kind,raw,nr):
    for i in range(nr):
        a,b = {},{}
        for plain,restricted,rs in raw:
            m = rs[i]
            if plain is not None:
                a[m] = max(a.get(m,plain),plain)
            if restricted is not None and sat(rs):
                b[m] = max(b.get(m,restricted),restricted)
        assert max(a.values())==3
        aa = {m for m,v in a.items() if v==3}
        bb = {m for m,v in b.items() if v==3}
        assert bb<=aa
        for j,S in enumerate((aa,bb)):
            univ[j].intersection_update(*(set(moved(p,m) for m in S) for p in P))
        hist[kind,len(aa & full),len(bb & full)] += 1
        total[kind] += 1

for y,A,B in seen:
    raw = [(None if a is None else a+s,None if b is None else b+s,rs)
           for a,b,(_,_,r) in zip(A,B,square[y]) for s,rs in cap(y,r)]
    collect("cap",raw,2)
    for z in range(3):
        if y and z:
            continue
        for _,C,E in bytype[z]:
            raw = []
            for a,b,(_,_,r) in zip(A,B,square[y]):
                for c,e,(_,_,r2) in zip(C,E,square[z]):
                    for s,rs in join(y,z,r,r2):
                        raw.append((None if a is None or c is None else a+c+s,
                                    None if b is None or e is None else b+e+s,rs))
            collect("join",raw,4)
print("exact marked-rim/context cases; histogram (site, unrestricted maximum triples, "
      "globally saturated maximum triples):",dict(total),dict(sorted(hist.items())),flush=True)
print("all-length universal signatures under rotation/reflection, plain then globally saturated:",
      [sorted(S) for S in univ],flush=True)
assert univ[0]==full
```
