```python
from collections import Counter
from functools import cache

E = (1, 1, 1, 1)

def step(v, i):
    a,b,c,d = v
    if i == 0: return -a,b+a,c,d
    if i == 1: return a+b,-b,c+b,d
    if i == 2: return a,b+3*c,-c,d+c
    return a,b,c+d,-d

def apply(v, word):
    for i in word:
        v = step(v,i)
    return v

@cache
def red(v):
    if v == E: return ()
    i = next(i for i in range(4) if v[i] < 0)
    return red(step(v,i)) + (i,)

def fmt(v):
    return ''.join('abcd'[i] for i in red(v)) or 'e'

def size(v):
    return len(red(v))

def eligible(v):
    return v[0] < 0 and v[3] < 0

def lower(v,i):
    return step(v,i) if v[i] < 0 else v

def raise_(v,i):
    return step(v,i) if v[i] > 0 else v

def jmax(v):
    return raise_(raise_(v,0),3)

@cache
def le(u,v):
    if u == v: return True
    if size(u) >= size(v): return False
    for i in reversed(red(v)):
        u = lower(u,i)
    return u == E

def minima(items):
    out = []
    for z in sorted(set(items),key=lambda v:(size(v),v)):
        if not any(le(y,z) for y in out):
            out.append(z)
    return tuple(out)

# Independent all-length certificate: compute the antichain of ALL minimal
# common upper bounds, not a search that tracks the forbidden vertices.
# For any minimal common upper bound w, a last letter i must shorten at
# least one requirement, or both are already <= wi. By lifting, wi bounds
# the lowered requirements. Conversely, raising any such bound by i
# gives a common upper bound. Taking minima therefore gives equality.
def mubs(u,v):
    return mub_ordered(*sorted((u,v)))

@cache
def mub_ordered(u,v):
    if le(u,v): return (v,)
    if le(v,u): return (u,)
    candidates = set()
    for i in range(4):
        a,b = lower(u,i),lower(v,i)
        if (a,b) != (u,v):
            candidates.update(raise_(z,i) for z in mubs(a,b))
    assert candidates and all(le(u,z) and le(v,z) for z in candidates)
    return minima(candidates)

small = {E:()}
layer = [E]
for n in range(1,6):
    nxt = []
    for v in layer:
        for i in range(4):
            z = step(v,i)
            if v[i] > 0 and z not in small:
                small[z] = small[v] + (i,)
                nxt.append(z)
    layer = nxt

P = [()]
for n in range(1,7):
    for s in ((1,2) if n < 6 else (1,)):
        P.append(tuple(s if j%2 == 0 else 3-s for j in range(n)))
groups = {}
for g in small.values():
    if len(g) <= 3:
        H = frozenset(apply(E,g+p+g[::-1]) for p in P)
        groups.setdefault(H,g)

rows = []
for H,g in groups.items():
    for m in small.values():
        mv = apply(E,m)
        C = {apply(h,m) for h in H}
        if min(map(size,C)) != len(m): continue
        rightstd = C == {apply(mv,p) for p in P}
        rs = [[] for _ in range(7)]
        for v in C:
            r = sum(size(z)<size(v) and (size(v)-size(z))%2 for z in C)
            rs[r].append(v)
        assert list(map(len,rs)) == [1,2,2,2,2,2,1]
        for k in range(2,6):
            rows.append((g,mv,k,tuple(rs[k]),tuple(rs[k+1]),
                         tuple(x for x in rs[k-2] if eligible(x)),
                         sum(not eligible(y) for y in rs[k-1]),rightstd))
assert len(rows) == 4*408

stats = Counter()
example = {}
for g,m,k,req,exc,bases,bad,rightstd in rows:
    if bad != 2 or not bases: continue
    U = mubs(*req)
    assert set(U) == set(minima(exc))
    for x in bases:
        typ = ('standard-left' if not g else
               'standard-right' if rightstd else 'neither')
        stats[k,len(U),typ] += 1
        key = (k,typ)
        rec = (sum(map(size,U)),fmt(m),fmt(x),fmt(apply(E,g)),
               sorted(map(fmt,req)),sorted(map(fmt,exc)),sorted(map(fmt,U)))
        if key not in example or rec < example[key]:
            example[key] = rec

print('Both rejected: counts by (k, number of minimal common upper bounds, coset type):',
      sorted(stats.items()),flush=True)
for key,rec in sorted(example.items()):
    print(key,'minimum, x, g, required, forbidden, minimal common upper bounds:',
          rec[1:],flush=True)

# The minimal J-maximal upper bounds are the minima of jmax(U).
# A nonprincipal slice at any top exists iff one such bound avoids all
# forbidden vertices; the shortest surviving bound is a shortest top.
allhist,basehist = Counter(),Counter()
for g,m,k,req,exc,bases,bad,rightstd in rows:
    U = mubs(*req)
    for name,bounds in [('unrestricted',U),('J',minima(map(jmax,U)))]:
        surviving = [z for z in bounds if not any(le(f,z) for f in exc)]
        h = min(map(size,surviving),default=-1)
        allhist[k,name,h] += 1
        if name == 'J':
            basehist[k,bad,h] += len(bases)

print('All 408 cosets: shortest realizing top, -1=none at any length')
for k in range(2,6):
    print(k,{name:sorted((h,n) for (a,b,h),n in allhist.items() if (a,b)==(k,name))
             for name in ('unrestricted','J')})
print('J-maximal base templates admitting some J-maximal top, by (k, rejected exits, shortest length):',
      sorted((key,n) for key,n in basehist.items() if key[2]>=0 and n))
```
