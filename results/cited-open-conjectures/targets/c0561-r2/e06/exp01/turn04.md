```python
from math import comb
from collections import Counter, defaultdict
from functools import lru_cache

# Exact size-conditioned Boolean feasibility. Fix every selected mask off
# rank 5, then compress the search over rank-5 membership variables by
# branching on whole missing-trace witness classes.
CAP = 115
U = 511
layers = [[x for x in range(512) if x.bit_count() == k] for k in range(10)]
five = layers[5]
idx = {x:i for i,x in enumerate(five)}
ALL = (1 << 126)-1
w = (252,224,189,144,84)

def subs(x):
    y = x
    while True:
        yield y
        if not y: break
        y = (y-1)&x

def comparable(x,y):
    return x&y in (x,y)

cone = [sum(1<<j for j,y in enumerate(five) if comparable(x,y))
        for x in range(512)]

# An exceptional four-probe forces a strict superset member and a member
# strictly below its five-point complement. Hence both halves of the rank
# range are occupied. Complement to have at most 63 members of ranks <=4.
# For low members and high members of ranks >=6 the forbidden rank-5
# cones are disjoint: an intersection would compare two members.
# Kruskal-Katona upper-shadow tables (lower shadows of colex complements).
up = []
for k in range(5):
    sh = set()
    tab = [0]
    for x in layers[9-k]:
        sh.update(x^b for b in (1<<j for j in range(9)) if x&b)
        tab.append(len(sh))
    up.append(tab)

def profiles(last, sizecap):
    ans = []
    def visit(k,occupied,size,p):
        if k>last:
            ans.append((p,occupied-size))
            return
        for add in range(min(sizecap-size,len(layers[k])-occupied)+1):
            z = up[k][occupied+add]
            if z-size-add<=126-CAP:
                visit(k+1,z,size+add,p+(add,))
    visit(0,0,0,())
    return ans

shapes = set()
for p,c in profiles(4,63):
    if not sum(p): continue
    for q,d in profiles(3,84):
        if c+d<=126-CAP:
            shapes.add(tuple(k for k,t in enumerate(p) for _ in range(t))+
                       tuple(9-k for k,t in enumerate(q) for _ in range(t)))
print("threshold, necessary off-layer rank multisets:",CAP,sorted(shapes),flush=True)

probes = sum(layers[:4],[]) + [U^y for y in five]
off = sum(map(len,layers[:4]))
ev = []
for s in probes:
    ev.append([(r,sum(1<<j for j,y in enumerate(five) if y&s==r))
               for r in subs(s)])
layerbits = [sum(1<<i for i,s in enumerate(probes) if s.bit_count()==k) for k in range(5)]

def check(B):
    bs = set(B)
    assert all(not any(y in bs for y in subs(x) if y!=x) for x in B)
    sh = [s for s in probes if len({s&x for x in B})==1<<s.bit_count()]
    h = [sum(s.bit_count()==k for s in sh) for k in range(5)]
    t = sum(s.bit_count()==4 and s not in bs and U^s not in bs for s in sh)
    return sum(c*n for c,n in zip(w,h))-252*len(B)-42*t,h,t

totals = Counter()
best = [None]
def test(X,forbid,stats):
    stats['off-layer orbits'] += 1
    free = ALL ^ forbid
    fullsize = free.bit_count()+len(X)
    budget = fullsize-CAP
    assert budget>=0
    # In a rank-5 layer the empty trace on a four-probe s has just one
    # potential witness, its complement. Handle these traces separately.
    # For any deletion set H, take H' to be the union of ALL other nonempty
    # witness classes contained in H and not witnessed by X. Adding H\H'
    # back changes shattering only at the four-probes complementary to the
    # added masks. Representation likewise changes only at those probes.
    # Their cost rises by at most 84 each, versus 252 gained per member.
    # Thus a minimum is attained at a union enumerated below.
    cause = defaultdict(int)
    ep = 0
    rep = sum(1<<idx[U^x] for x in X if x.bit_count()==4)
    for i,(s,events) in enumerate(zip(probes,ev)):
        hit = {x&s for x in X}
        for r,ys in events:
            if r in hit: continue
            if i>=off and r==0:
                ep |= 1<<(i-off)
            else:
                z = free & ys
                if z.bit_count()<=budget:
                    cause[z] |= 1<<i
    base = cause.pop(0,0)
    patterns = sorted(cause, key=int.bit_count)
    visited = {0}
    queue = [0]
    while queue:
        H = queue.pop()
        miss = base | (((H|forbid)&ep)<<off)
        for z in patterns:
            if H&z==z:
                miss |= cause[z]
            else:
                zz = H|z
                if zz.bit_count()<=budget and zz not in visited:
                    visited.add(zz)
                    queue.append(zz)
        kept = free ^ H
        sh = ~miss
        h = [(sh&b).bit_count() for b in layerbits]
        t = ((sh>>off)&(ALL^(rep|kept))).bit_count()
        size = len(X)+kept.bit_count()
        v = sum(c*n for c,n in zip(w,h))-252*size-42*t
        if 'min' not in stats or v<stats['min']:
            stats['min'] = v
        if best[0] is None or v<best[0]:
            B = list(X)+[y for j,y in enumerate(five) if kept>>j&1]
            assert check(B)==(v,h,t)
            best[:] = [v,X,[y for j,y in enumerate(five) if H>>j&1],size,h,t]
            if v<0:
                print("CREDIT COUNTEREXAMPLE:",B,v,h,t,flush=True)
                raise SystemExit
    stats['rank-5 union states'] += len(visited)

# Up to coordinate permutations, an ordered mask list is encoded exactly
# by the sorted nine column signatures. Also identify permutations of
# same-rank masks, but never impose any symmetry on the family.
def search(shape):
    seen = [set() for _ in range(len(shape)+1)]
    stats = Counter()
    def rec(X,blocked,sig):
        d = len(X)
        if blocked.bit_count() > 126+len(shape)-CAP: return
        key = tuple(sorted(sig))
        if key in seen[d]: return
        seen[d].add(key)
        todo = [key]
        while todo:
            u = todo.pop()
            for j in range(d-1):
                if shape[j]!=shape[j+1]: continue
                b = 1<<j
                v = tuple(sorted(x ^ (3*b if ((x^(x>>1))&b) else 0) for x in u))
                if v not in seen[d]:
                    seen[d].add(v)
                    todo.append(v)
        if d==len(shape):
            test(X,blocked,stats)
            return
        for x in layers[shape[d]]:
            z = blocked|cone[x]
            if z.bit_count()>126+len(shape)-CAP or any(comparable(x,y) for y in X):
                continue
            rec(X+(x,),z,tuple(u|(((x>>j)&1)<<d) for j,u in enumerate(sig)))
    rec((),0,(0,)*9)
    return stats

for shape in sorted(shapes,key=lambda s:(len(s),s)):
    a = search(shape)
    totals.update({k:v for k,v in a.items() if k!='min'})
    print("off-layer ranks, checked orbits, union states, minimum scaled slack:",
          shape,a['off-layer orbits'],a['rank-5 union states'],a.get('min'),flush=True)
print("totals",dict(totals),"best [scaled slack, fixed masks, extra deleted fives, size, h, t]:",
      best,flush=True)
```
