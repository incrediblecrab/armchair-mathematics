```python
from collections import Counter
from itertools import combinations
from time import monotonic
import numpy as np

m, h, n = 7, 5, 35
majority = 369098752

def right(s, d):
    return ((s >> d) | (s << (5-d))) & 31

local = [[a & right(a,1) & b & right(b,2) for b in range(32)] for a in range(32)]

def inds(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def solve(X, seconds):
    X = tuple(X)
    offset = {x: 5*i for i,x in enumerate(X)}
    fibres = set(X) | {(x+1)%7 for x in X}
    unit = 1 << (35-5*len(fibres))
    raw = Counter({0:1})
    for start in X:
        if (start-1)%7 in X:
            continue
        run = [start]
        while (run[-1]+1)%7 in X:
            run.append((run[-1]+1)%7)
        block = Counter()
        def visit(j,a,s):
            if j == len(run):
                block[s] += 1
                return
            off = offset[run[j]]
            for b,p in enumerate(local[a]):
                visit(j+1,b,s | (p << off))
        for a in range(32):
            visit(0,a,0)
        raw = Counter({s|p: u*v for s,u in raw.items() for p,v in block.items()})
    assert sum(raw.values())*unit == 1<<35

    def orbit(s):
        return [sum(right((s>>off)&31,j)<<off for off in offset.values())
                for j in range(5)]
    reps = [s for s in raw if s == min(orbit(s)) and all(s&q for q in orbit(s))]
    orb = np.array([orbit(s) for s in reps],dtype=np.int32).T.copy()
    weights = [sum(raw[q] for q in set(o)) for o in orb.T.tolist()]
    closed = []
    for p in reps:
        meets = np.all((orb & p)!=0,axis=0)
        closed.append(int.from_bytes(np.packbits(meets,bitorder="little").tobytes(),"little"))

    twins = {}
    for i,c in enumerate(closed):
        twins.setdefault(c,[]).append(i)
    groups = sorted(twins.values(),key=lambda G: -closed[G[0]].bit_count())
    size = len(groups)
    allv = (1<<size)-1
    leaders = [G[0] for G in groups]
    ix = np.array(leaders,dtype=np.intp)
    conflict = []
    for i in leaders:
        packed = np.frombuffer(closed[i].to_bytes((len(reps)+7)//8,"little"),dtype=np.uint8)
        row = np.unpackbits(packed,bitorder="little")[ix]
        conflict.append(allv ^ int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little"))
    w = [sum(weights[j] for j in G) for G in groups]
    wm = [sum(1<<i for i,z in enumerate(w) if (z>>b)&1)
          for b in range(max(w).bit_length())]
    def weight(s):
        return sum((s&t).bit_count()<<b for b,t in enumerate(wm))
    def check(s):
        assert all(not (s & conflict[i]) for i in inds(s))
        return weight(s)

    best, sol = 0, 0
    for off in offset.values():
        seed = sum(1<<i for i,G in enumerate(groups)
                   if any(((reps[j]>>off)&31).bit_count() >= 3 for j in G))
        value = check(seed)
        if value > best:
            best,sol = value,seed
    assert best*unit >= majority
    for order in [sorted(range(size),key=lambda i:-w[i]),
                  sorted(range(size),key=lambda i:conflict[i].bit_count())]:
        s = 0
        for i in order:
            if not (s&conflict[i]):
                s |= 1<<i
        if check(s)>best:
            best,sol = weight(s),s

    # Each layer is a set of pairwise conflicting vertices and can
    # contribute at most one copy of its layer weight to any clique.
    def cover(s, budget):
        left = w.copy()
        rem = weight(s)
        paid = 0
        while s and paid+rem>budget:
            t = s
            block = []
            while t:
                b = t&-t
                i = b.bit_length()-1
                block.append(i)
                t &= conflict[i]
            cost = min(left[i] for i in block)
            if paid+cost > budget:
                return s
            paid += cost
            rem -= cost*len(block)
            for i in block:
                left[i] -= cost
                if not left[i]:
                    s ^= 1<<i
        return 0

    # A complete covering gives a valid upper bound even on a timeout.
    def root_upper():
        left = w.copy()
        s = allv
        upper = 0
        while s:
            t = s
            block = []
            while t:
                i = (t&-t).bit_length()-1
                block.append(i)
                t &= conflict[i]
            cost = min(left[i] for i in block)
            upper += cost
            for i in block:
                left[i] -= cost
                if not left[i]:
                    s ^= 1<<i
        return upper

    upper = root_upper()
    print("columns",X,"eligible orbits",len(reps),"twin classes",size,
          "initial interval",best*unit,upper*unit,flush=True)
    deadline = monotonic()+seconds
    calls = 0
    def search(s,chosen,value):
        nonlocal best,sol,calls
        calls += 1
        if monotonic()>deadline:
            raise TimeoutError
        if value+weight(s)<=best:
            return
        force = sum(1<<i for i in inds(s) if not (s&conflict[i]))
        s ^= force
        chosen |= force
        value += weight(force)
        if value > best:
            best,sol = value,chosen
        branch = cover(s,best-value)
        while branch:
            # Visit the most heavily constrained remaining vertex first.
            i = branch.bit_length()-1
            b = 1<<i
            s ^= b
            branch ^= b
            search(s & ~conflict[i],chosen|b,value+w[i])
            if value+weight(s)<=best:
                break
    try:
        search(allv,0,0)
        upper = best
    except TimeoutError:
        pass
    assert check(sol) == best
    print("columns",X,"nodes",calls,"certified interval",best*unit,upper*unit,
          "exact",best==upper,flush=True)
    if best*unit>majority:
        print("selected reps (five phase bits per column in listed order)",
              sorted(reps[j] for i in inds(sol) for j in groups[i]),flush=True)

triples = sorted({min(tuple(sorted((x+a)%7 for x in C)) for a in range(7))
                  for C in combinations(range(7),3)})
print("all three-column choices up to translation",triples,flush=True)
for X in triples:
    solve(X,45)
```
