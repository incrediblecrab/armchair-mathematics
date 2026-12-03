```python
from itertools import product
from collections import defaultdict, deque, Counter
from functools import reduce
from operator import or_
from time import monotonic

C, I = range(4), range(5)
def shift(w, t):
    return w[t:] + w[:t]
def ren(w):
    a = list(dict.fromkeys(w))
    a += [c for c in C if c not in a]
    return tuple(a.index(c) for c in C)
def norm(w):
    d = ren(w)
    return tuple(d[c] for c in w)
def mask(cs):
    return reduce(or_, (1 << c for c in cs), 0)
def sat(m):
    return 15 if m.bit_count() >= 3 else m
def terminal(p):
    A = set(C) - {p[i] for i in (0,2,3,4)}
    B = set(C) - {p[i] for i in (0,1,2)}
    return any(a != b for a in A for b in B)

P = sorted({norm(p) for p in product(C, repeat=5)
            if all(p[i] != p[i-1] for i in I)})
ks = [k for k in product(range(5),repeat=5)
      if sum(k)==5 and k==min(shift(k,t) for t in I)]
F = (15,)*5
remap = {d: tuple(mask(d[c] for c in C if m>>c&1) for m in range(16))
         for d in {ren(w) for w in product(C,repeat=5)}}
def spin(state,t):
    p,m = state
    w = shift(p,t)
    d = ren(w)
    return tuple(d[c] for c in w), tuple(remap[d][a] for a in shift(m,t))

def arcs(k):
    jsets = []
    a = 0
    for v in k:
        jsets.append(tuple((a+t)%5 for t in range(v+1)))
        a += v
    inv = [[j for j in I if i in jsets[j]] for i in I]
    result = defaultdict(list)
    for p in P:
        for q in product(*(set(C)-{p[i] for i in J} for J in jsets)):
            if any(q[j]==q[j-1] for j in I):
                continue
            d = ren(q)
            qm = tuple(sat(mask(d[c] for c in
                       (q[j-1],q[(j+1)%5])+tuple(p[i] for i in jsets[j])))
                       for j in I)
            add = tuple(mask(q[j] for j in J) for J in inv)
            result[p].append((add,(norm(q),qm)))
    return result
raw = [arcs(k) for k in ks]

def sweep(fully_marked, budget):
    # Fully marked: the proper skeleton condition is necessary, and assigning
    # every marker the missing color satisfies its three incident corners.
    # Plain: require three neighbors already on the skeleton when retiring
    # each vertex. Such a witness also works for EVERY subset of face marks.
    seeds = set()
    for p in P:
        for h in set(C)-set(p):
            m = tuple(sat(mask((h,p[i-1],p[(i+1)%5]))) for i in I)
            seeds.add((p,F if fully_marked else m))
    U = set(seeds)
    for g in raw:
        for row in g.values():
            for _,(p,m) in row:
                U.update(spin((p,F if fully_marked else m),t) for t in I)
    states = sorted(U,key=lambda x:(-x[1].count(15),x))
    ix = {x:i for i,x in enumerate(states)}
    n = len(states)
    groups = {p:[i for i,(q,_) in enumerate(states) if p==q] for p in P}
    down, rot = [], []
    for p,m in states:
        down.append(sum(1<<j for j in groups[p]
                        if all((a&b)==a for a,b in zip(states[j][1],m))))
        rot.append(tuple(ix[spin((p,m),t)] for t in I))
    tables = []
    for g in raw:
        table = []
        for p,m in states:
            val = 0
            for extra,(q,z) in g[p]:
                if fully_marked or all((a|b).bit_count()>=3 for a,b in zip(m,extra)):
                    val |= down[ix[q,F if fully_marked else z]]
            table.append(val)
        tables.append(table)
    def maximal(s):
        while s:
            i = (s&-s).bit_length()-1
            yield i
            s &= ~down[i]
    def rotations(s):
        ids = tuple(maximal(s))
        return {reduce(or_,(down[rot[i][t]] for i in ids),0) for t in I}
    byword = {p:sum(1<<i for i in js) for p,js in groups.items()}
    terms = [[b for p,b in byword.items() if terminal(shift(p,t))] for t in I]
    start = reduce(or_,(down[ix[x]] for x in seeds),0)
    basis = set(rotations(start))
    queue = deque([(start,())])
    checked, generated, best, deepest = 0, 0, 99, 0
    deadline = monotonic()+budget
    while queue:
        s,path = queue.popleft()
        if s not in basis:
            continue
        checked += 1
        deepest = max(deepest,len(path))
        hits = [sum(bool(s&b) for b in row) for row in terms]
        best = min(best,min(hits))
        if min(hits)==0:
            print("MISS", "full" if fully_marked else "strong plain",
                  "path (incoming offset, k):",path,"terminal offset:",hits.index(0),
                  "states:",n,"checked:",checked,flush=True)
            return
        if monotonic()>deadline:
            print("TIME LIMIT",fully_marked,n,checked,len(basis),len(queue),deepest,best,flush=True)
            return
        mx = tuple(maximal(s))
        inputs = {}
        for t in I:
            ids = tuple(sorted(rot[i][t] for i in mx))
            inputs.setdefault(ids,t)
        for ids,t in inputs.items():
            for k,table in zip(ks,tables):
                out = reduce(or_,(table[i] for i in ids),0)
                generated += 1
                # If A is contained in B, every suffix that works from A
                # works from B. Only minimal ideals need further exploration.
                if any((out&a)==a for a in basis):
                    continue
                orb = rotations(out)
                basis = {a for a in basis if not any((a&b)==b for b in orb)}
                basis.update(orb)
                queue.append((out,path+((t,k),)))
    mins = Counter(min(sum(bool(s&b) for b in row) for row in terms) for s in basis)
    print("CLOSED", "full" if fully_marked else "strong plain",
          "states",n,"checked",checked,"transitions",generated,"basis incl rotations",len(basis),
          "max checked depth",deepest,"minimum hits",best,"basis hits",sorted(mins.items()),
          flush=True)

print("collar shapes modulo output rotations:",len(ks),flush=True)
sweep(True,35)
sweep(False,220)
```
