```python
from itertools import product
from functools import cache
from collections import Counter, deque

# Self-contained: no files or tables from earlier runs.
C = range(4)
bit = (1, 2, 4, 8)
sat = tuple(15 if x.bit_count() >= 3 else x for x in range(16))
def J(x, y): return sat[x | y]
def pack(a, b, l, r): return a | (b << 4) | (l << 8) | (r << 12)
def unpack(v): return (v & 15, (v >> 4) & 15, (v >> 8) & 15, v >> 12)

def maximal(rows):
    kept = []
    for v in sorted(set(rows), key=lambda x: (-x.bit_count(), x)):
        if not any((v & w) == v for w in kept):
            kept.append(v)
    return tuple(kept)

# Boundary row = seen masks at guard g, guard h, left end, right end.
@cache
def path(g, h, x, y, d):
    if len(d) == 1:
        m = int(d)
        if (m & 1 and len({g,x,y}) < 3) or (m & 2 and len({h,x,y}) < 3):
            return ()
        return maximal(pack(sat[bit[x]|bit[y]|u], sat[bit[x]|bit[y]|v],
                            sat[bit[g]|bit[h]|bit[y]|u|v],
                            sat[bit[g]|bit[h]|bit[x]|u|v])
                       for u in (bit if m & 1 else (0,))
                       for v in (bit if m & 2 else (0,)))
    rows = set()
    for z in C:
        left = path(g,h,x,z,d[:-1])
        right = path(g,h,z,y,d[-1])
        for a,b,l,k in map(unpack,left):
            for A,B,K,r in map(unpack,right):
                if J(k,K) == 15:
                    rows.add(pack(J(a,A),J(b,B),l,r))
    return maximal(rows)

types = [q for q in product(C, repeat=4)
         if tuple(dict.fromkeys(q)) == tuple(range(len(set(q))))]
@cache
def profile(d):
    return tuple(path(*q,d) for q in types)
@cache
def below(d,e):
    return all(all(any((v & w) == v for w in B) for v in A)
               for A,B in zip(profile(d),profile(e)))

# For lengths >=2, each guard already has degree >=3. A harder row
# relation stays harder after right extension and mask-join testing.
digits = "0123"
pairs = [''.join(p) for p in product(digits,repeat=2)]
basis, pending = [], deque()
def insert(d):
    if any(below(e,d) for e in basis): return
    basis[:] = [e for e in basis if not below(d,e)]
    basis.append(d)
    pending.append(d)

for d in pairs: insert(d)
print("length-two minimal profiles",basis,flush=True)
while pending:
    d = pending.popleft()
    if d in basis:
        for i in digits: insert(d+i)
basis.sort(key=lambda d:(len(d),d))
assert all(any(below(e,d) for e in basis)
           for d in pairs + [e+x for e in basis for x in digits])
print("all-length right-inductive basis",basis,"boundary color orbits",len(types),flush=True)

alpha = [('V',d) for d in list(digits)+basis] + [('H',d) for d in basis]
@cache
def entry(q,b,s):
    o,d = q
    if o == 'V':
        return tuple((t,*unpack(v)) for t in C for v in path(0,b,s,t,d))
    return tuple((t,a,B,l,r) for t in C for l,r,a,B in map(unpack,path(s,t,0,b,d)))

initial = tuple((s,0,0,0) for s in C)
@cache
def advance(st,q,b):
    rows = [set() for _ in C]
    for s,A,B,L in st:
        for t,a,c,l,r in entry(q,b,s):
            if J(L,l) == 15:
                rows[t].add(pack(J(A,a),J(B,c),r,0))
    return tuple((t,*unpack(v)[:3]) for t in C for v in maximal(rows[t]))

def advance2(st,q): return tuple(advance(st[b],q,b) for b in (0,1))
def accept(st,need=(3,3)):
    return tuple(any(r == 15 and a.bit_count() >= need[0] and b.bit_count() >= need[1]
                     for _,a,b,r in z) for z in st)

def open_search():
    seen, todo = {}, deque()
    singles, longer = Counter(), Counter()
    for q in alpha:
        st = advance2((initial,initial),q)
        need = (3,3)
        if q[0] == 'V' and len(q[1]) == 1:
            m = int(q[1])
            need = (2+bool(m&1),2+bool(m&2))
        ans = accept(st,need)
        singles[ans] += 1
        if not any(ans):
            print("REJECT singleton",q,"pole thresholds",need,flush=True)
            return
        if st not in seen:
            seen[st] = (q,)
            todo.append(st)
    while todo:
        st = todo.popleft()
        for q in alpha:
            z = advance2(st,q)
            ans = accept(z)
            longer[ans] += 1
            if not any(ans):
                print("REJECT open word",seen[st]+(q,),"pole acceptance",ans,flush=True)
                return
            if z not in seen:
                seen[z] = seen[st]+(q,)
                todo.append(z)
    print("open exhaustion: alphabet",len(alpha),"macrostate pairs",len(seen),
          "singleton orbit acceptance",dict(singles),"longer transitions",dict(longer),
          "shortest reaching lengths",dict(Counter(map(len,seen.values()))),flush=True)
open_search()
```
