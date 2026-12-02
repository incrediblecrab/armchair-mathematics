```python
from collections import Counter
from itertools import combinations, product
from random import Random
from time import monotonic
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mesh(seed, patches):
    rng = Random(seed)
    m, levels = 4+seed%3, 3+(seed//3)%2
    hole = m
    n = m*levels+2
    F = []
    for i in range(m):
        j = (i+1)%m
        F.extend([(i,j,n-2), ((levels-1)*m+i,(levels-1)*m+j,n-1)])
    for h in range(levels-1):
        for i in range(m):
            j = (i+1)%m
            square = [h*m+i,h*m+j,(h+1)*m+j,(h+1)*m+i]
            turn = rng.randrange(2)
            if hole in square and seed%4 and rng.randrange(4):
                turn = 1-square.index(hole)%2
            a,b,c,d = square[turn:]+square[:turn]
            length = rng.choice((1,2,2,3,3,4) if hole in (b,d) else (0,1,1,2,2,3))
            path = [a,*range(n,n+length),c]
            n += length
            for x,y in zip(path,path[1:]):
                F.extend(((x,y,b),(y,x,d)))
    F = [tuple(sorted(f)) for f in F if hole not in f]
    E = Counter(e for f in F for e in combinations(f,2))
    bd = {}
    for (a,b),t in E.items():
        if t==1:
            bd.setdefault(a,[]).append(b)
            bd.setdefault(b,[]).append(a)
    assert all(len(s)==2 for s in bd.values())
    start = min(bd)
    rim = [start,min(bd[start])]
    while True:
        t = next(v for v in bd[rim[-1]] if v!=rim[-2])
        if t==start:
            break
        assert t not in rim
        rim.append(t)
    assert len(rim)==len(bd)
    # Insert octahedral disks near the hole. Their three new vertices
    # cannot all meet their demand in any proper base coloring.
    candidates = sorted(f for f in F if any(v in bd for v in f))
    rng.shuffle(candidates)
    chosen = []
    for i in range(patches):
        f = max(candidates, key=lambda g: (
            any(len(set(g)&set(t))==2 for t in chosen),
            sum(v in bd for v in g)))
        candidates.remove(f)
        chosen.append(f)
        F.remove(f)
        F.extend(t for t in product(*[(v,n+j) for j,v in enumerate(f)]) if t!=f)
        n += 3
    order = rim+sorted(set(range(n))-{hole}-set(rim))
    idx = {x:i for i,x in enumerate(order)}
    return len(order),len(rim),sorted(tuple(sorted(idx[x] for x in f)) for f in F)

def hall(U,A):
    slots = []
    for v in bits(U):
        a = A[v]
        slots.extend([a&U]*max(0,min(3,a.bit_count())-(a&~U).bit_count()))
    if len(slots)<=1:
        return 0
    owner = {}
    def aug(i,seen):
        for w in bits(slots[i]):
            if w not in seen:
                seen.add(w)
                if w not in owner or aug(owner[w],seen):
                    owner[w]=i
                    return True
        return False
    return sum(not aug(i,set()) for i in range(len(slots)))

def scan(seed,patches,limit,deadline):
    n,r,F = mesh(seed,patches)
    V,ALL = (1<<n)-1,(1<<len(F))-1
    assert len(F)==len(set(F))==2*n-r-2
    E = Counter(e for f in F for e in combinations(f,2))
    assert set(E.values())=={1,2}
    assert {e for e,t in E.items() if t==1}=={
        tuple(sorted((i,(i+1)%r))) for i in range(r)}
    A,I = [0]*n,[0]*n
    fm = []
    for j,f in enumerate(F):
        mask = sum(1<<v for v in f)
        fm.append(mask)
        for v in f:
            A[v] |= mask^(1<<v)
            I[v] |= 1<<j
    N = [tuple(bits(a)) for a in A]
    tabs = []
    for i in range(0,len(F),8):
        tab = [0]
        for t in fm[i:i+8]:
            tab += [v|t for v in tab]
        tabs.append(tab)
    def uncovered(hit):
        marked,t = ALL^hit,0
        for tab in tabs:
            t |= tab[marked&255]
            marked >>= 8
        return V^t

    x = lambda v,c: 1+4*v+c
    q = [4*n+v+1 for v in range(n)]
    p = [5*n+j+1 for j in range(len(F))]
    clauses = [[x(0,0)]]
    for v in range(n):
        clauses.append([x(v,c) for c in range(4)])
        clauses.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        d = min(3,len(N[v]))
        for S in combinations(range(4),d-1):
            clauses.append([-q[v]]+[x(w,c) for w in N[v] for c in range(4) if c not in S])
    for j,f in enumerate(F):
        clauses.extend([-p[j],-x(a,c),-x(b,c)] for a,b in combinations(f,2) for c in range(4))

    stat,hist = Counter(),Counter()
    example = None
    good,improper,cores = [],[],[]
    def witness(solver):
        pos = set(solver.get_model())
        c = tuple(next(c for c in range(4) if x(v,c) in pos) for v in range(n))
        bad = sum(1<<v for v in range(n) if len({c[w] for w in N[v]})<min(3,len(N[v])))
        nonrain = sum(1<<j for j,(a,b,d) in enumerate(F) if len({c[a],c[b],c[d]})!=3)
        return bad,nonrain,c
    def verify(c,marked):
        adj = [list(ns) for ns in N]
        col = list(c)
        for j in bits(marked):
            t = F[j]
            missing = set(range(4))-{c[v] for v in t}
            assert len(missing)==1
            w = len(adj)
            for v in t:
                adj[v].append(w)
            adj.append(t)
            col.append(missing.pop())
        return all(len({col[w] for w in ns})>=min(3,len(ns)) for ns in adj)

    layers = [dict() for _ in range(limit+1)]
    def insert(hit):
        u = uncovered(hit)
        k = u.bit_count()
        if k<=limit:
            layers[k][u]=hit
    for v in range(r):
        insert(I[v])
    with Minisat22(bootstrap_with=clauses) as s:
        for k in range(1,limit+1):
            layer = layers[k]
            # Complete a layer before reporting its counts.
            for U,hit in layer.items():
                stat[k,"closed"] += 1
                if k<limit:
                    around = 0
                    for v in bits(U):
                        around |= A[v]
                    for w in bits(around&~U):
                        insert(hit|I[w])
                h = hall(U,A)
                if not h:
                    continue
                hist[h] += 1
                stat[k,"hall"] += 1
                marked = ALL^hit
                us = tuple(bits(U))
                active = [q[v] for v in us]
                wit = next((w for w in good if not w[0]&U),None)
                if wit is None and not any(U&t==t for t in cores):
                    if s.solve(assumptions=p+active):
                        wit = witness(s)
                        assert not wit[1] and not wit[0]&U
                        good[:] = [w for w in good if wit[0]&~w[0]]
                        good.append(wit)
                    else:
                        core = set(s.get_core())
                        t = sum(1<<v for v in us if q[v] in core)
                        assert t
                        cores[:] = [a for a in cores if t&~a]
                        cores.append(t)
                must_improper = wit is None
                if must_improper:
                    stat[k,"must_improper"] += 1
                    wit = next((w for w in improper if not (w[0]&U or w[1]&marked)),None)
                    if wit is None:
                        if not s.solve(assumptions=active+[p[j] for j in bits(marked)]):
                            print("CANDIDATE",dict(seed=seed,patches=patches,n=n,rim=r,
                                  F=F,U=us,marked=[F[j] for j in bits(marked)]),flush=True)
                            raise SystemExit
                        wit = witness(s)
                        improper.append(wit)
                assert not (wit[0]&U or wit[1]&marked)
                assert verify(wit[2],marked)
                stat[k,"full"] += 1
                score = (must_improper,h,sum(v>=r for v in us))
                if example is None or score>example[0]:
                    example = (score,(seed,patches,n,r),us,''.join(map(str,wit[2])),marked.bit_count())
            layer.clear()
            if monotonic()>deadline:
                break
    return n,r,k,stat,hist,example

start = monotonic()
tot,hists,examples,orders = {},{},{},[]
for seed in range(32):
    for patches in (0,1,2):
        limit = 8
        n,r,k,s,h,b = scan(seed,patches,limit,min(start+225,monotonic()+12))
        orders.append((seed,patches,n,r,k))
        tot.setdefault(patches,Counter()).update(s)
        hists.setdefault(patches,Counter()).update(h)
        if b and (patches not in examples or b[0]>examples[patches][0]):
            examples[patches]=b
        print("DISK seed patches n rim complete_k closed hall improper",
              seed,patches,n,r,k,sum(s[i,"closed"] for i in range(1,k+1)),sum(h.values()),
              sum(s[i,"must_improper"] for i in range(1,k+1)),flush=True)
        if monotonic()>start+210:
            break
    if monotonic()>start+210:
        break
for p,s in tot.items():
    print("PATCHES",p,"k : disks_exhausted closed deficient full_verified must_improper")
    for k in range(1,9):
        print(k,sum(a==p and z>=k for _,a,_,_,z in orders),
              *(s[k,v] for v in ("closed","hall","full","must_improper")))
    print("DEFICITS",sorted(hists[p].items()),"EXAMPLE",examples.get(p))
```
