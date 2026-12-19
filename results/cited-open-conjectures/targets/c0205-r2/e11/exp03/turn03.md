```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Minisat22
from pysat.card import ITotalizer

V = range(15)
ALL = (1 << 15) - 1
faces = [(t, 3+(t+1)%3, 3+(t+2)%3) for t in range(3)]
blocks = [f + tuple(range(6+3*t, 9+3*t)) for t,f in enumerate(faces)]
E = {(u,v) for u,v in combinations(range(6),2) if u%3 != v%3}
for block in blocks:
    E.update(tuple(sorted((block[i],block[j]))) for i,j in combinations(range(6),2)
             if i%3 != j%3)
arcs = sorted(E | {(v,u) for u,v in E})
m = len(arcs)
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
out, inc, nbr = ([0]*15 for _ in range(3))
for j,(u,v) in enumerate(arcs):
    out[u] |= 1 << j
    inc[v] |= 1 << j
    nbr[u] |= 1 << v
def unions(rows):
    a = [0]*(ALL+1)
    for x in range(1,ALL+1):
        b = x & -x
        a[x] = a[x^b] | rows[b.bit_length()-1]
    return a
ou, iu = map(unions,(out,inc))
bad = [sum(1 << v for v in V if (nbr[v] & ~T).bit_count() < 3)
       for T in range(ALL+1)]
pairs = [sum(1 << v for v in p) for p in combinations(V,2)]
gatepairs = {sum(1 << v for v in p) for F in faces for p in combinations(F,2)}
firstgate = {sum(1 << v for v in p) for p in combinations(faces[0],2)}
cuts = set()
for S in pairs:
    rest = ALL ^ S
    A = (rest-1) & rest
    while A:
        B = rest ^ A
        if not (A & bad[B] or B & bad[A]):
            cuts.add(ou[A] & iu[B])
        A = (A-1) & rest
mins = []
for Q in sorted(cuts,key=lambda q:(q.bit_count(),q)):
    if not any((P & Q) == P for P in mins):
        mins.append(Q)
assert len(mins) == 42 and all(q.bit_count()==2 for q in mins)
partners = [set() for _ in arcs]
for Q in mins:
    a,b = bits(Q)
    partners[a].add(b)
    partners[b].add(a)

cnf = []
nv = m
def fresh():
    global nv
    nv += 1
    return nv
def semideg(mask):
    K = [j+1 for j in bits(mask)]
    d, h = len(K), fresh()
    cnf.extend(map(list,combinations(K,d-2)))
    cnf.extend([-h,*c] for c in combinations(K,d-3))
    cnf.extend([h,*(-a for a in c)] for c in combinations(K,4))
    return h
O = list(map(semideg,out))
I = list(map(semideg,inc))
cnf.extend([O[v],I[v]] for v in V)
cnf.extend([j+1 for j in bits(Q)] for Q in mins)
# A present heavy arc is removable iff every partner is present.
rem = []
for j,(u,v) in enumerate(arcs):
    r = fresh()
    L = [j+1,O[u],I[v],*(i+1 for i in partners[j])]
    cnf.extend([-r,x] for x in L)
    cnf.append([r,*(-x for x in L)])
    rem.append(r)

local = [j for j,(u,v) in enumerate(arcs) if 6 <= max(u,v) < 9]
inside = [j for j in local if min(arcs[j]) >= 6]
boundary = [j for j in local if j not in inside]
assert (len(local),len(inside),len(boundary)) == (18,6,12)
print("Local arc, all partners in inclusion-minimal crossing masks:")
for j in local:
    print(arcs[j], sorted(arcs[i] for i in partners[j]))
def totalizer(J):
    global nv
    with ITotalizer(lits=[rem[j] for j in J],ubound=len(J),top_id=nv) as t:
        cnf.extend(t.cnf.clauses)
        nv = t.top_id
        return list(t.rhs)
rhs, irhs, brhs = map(totalizer,(local,inside,boundary))
with Minisat22(bootstrap_with=cnf) as solver:
    def optimum(assumptions,T):
        if not solver.solve(assumptions=assumptions):
            return None, None
        lo,hi = 0,len(T)
        while lo < hi:
            mid = (lo+hi)//2
            if solver.solve(assumptions=assumptions+[-T[mid]]):
                hi = mid
            else:
                lo = mid+1
        assert solver.solve(assumptions=assumptions+([-T[lo]] if lo < len(T) else []))
        return lo, set(solver.get_model())
    print("Unconditional local minima, internal / boundary / combined:",
          [optimum([],T)[0] for T in (irhs,brhs,rhs)], flush=True)
    hist = Counter()
    best, saved = len(local)+1, None
    for s in range(4):
        for miss in combinations(local,s):
            covered = [v for j in miss for v in arcs[j] if v>=6]
            if len(covered) != len(set(covered)):
                continue
            fixed = [-(j+1) if j in miss else j+1 for j in local]
            k,M = optimum(fixed,rhs)
            hist[s,k] += 1
            if k is not None and k < best:
                best,saved = k,M
    print("Histogram (missing arcs, minimum removable lobe arcs over all strong completions):")
    for s in range(4):
        print(s, {str(k):v for (z,k),v in hist.items() if z==s})
    print("patterns:",sum(hist.values()),"best:",best,flush=True)

D = [e for j,e in enumerate(arcs,1) if j in saved]
adj = [sum(1<<v for x,v in D if x==u) for u in V]
deg = [(sum(y==v for x,y in D),adj[v].bit_count()) for v in V]
def reach(u,S,skip=None):
    R = F = 1<<u
    while F:
        N = 0
        for x in bits(F):
            N |= adj[x] & (~(1<<skip[1]) if skip and x==skip[0] else -1)
        F = N & ~R & ~S
        R |= F
    return R
sets = [0]+[1<<v for v in V]+pairs
assert all(min(d)>=3 and max(d)>3 for d in deg)
assert all(reach(u,S)==(ALL^S) for S in sets for u in bits(ALL^S))
stats = Counter()
localrem = []
for j,(u,v) in enumerate(arcs):
    if (u,v) not in D:
        continue
    ws = {S for S in sets if not S & ((1<<u)|(1<<v))
          and not reach(u,S,(u,v)) & (1<<v)}
    assert (not ws) == (rem[j] in saved)
    if j in local and deg[u][1]>3 and deg[v][0]>3:
        stats["heavy"] += 1
        stats["own_gate_pair"] += bool(ws & firstgate)
        stats["any_gate_pair"] += bool(ws & gatepairs)
        stats["any_separator"] += bool(ws)
        if not ws:
            localrem.append((u,v))
assert len(localrem)==best
print("Direct reachability check of optimum example, first lobe:",dict(stats))
print("Noncritical first-lobe arcs in that example:", localrem)
```
