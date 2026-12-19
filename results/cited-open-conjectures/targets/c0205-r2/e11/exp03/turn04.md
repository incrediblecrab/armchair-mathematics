```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Glucose4
from pysat.card import ITotalizer

V = range(15)
ALL = (1 << 15) - 1
faces = [(t, 3+(t+1)%3, 3+(t+2)%3) for t in range(3)]
blocks = [f + tuple(range(6+3*t, 9+3*t)) for t,f in enumerate(faces)]
edges = {(u,v) for u,v in combinations(range(6),2) if u%3 != v%3}
for block in blocks:
    edges.update(tuple(sorted((block[i],block[j]))) for i,j in combinations(range(6),2)
                 if i%3 != j%3)
arcs = sorted(edges | {(v,u) for u,v in edges})
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def mask(vertices):
    return sum(1 << v for v in vertices)
def unions(rows):
    a = [0]*(ALL+1)
    for x in range(1,ALL+1):
        b = x & -x
        a[x] = a[x^b] | rows[b.bit_length()-1]
    return a
out = [mask(j for j,(u,v) in enumerate(arcs) if u == x) for x in V]
inc = [mask(j for j,(u,v) in enumerate(arcs) if v == x) for x in V]
nbr = [mask(v for u,v in arcs if u == x) for x in V]
ou,iu = map(unions,(out,inc))
pairs = [mask(p) for p in combinations(V,2)]
gates = {mask(p) for f in faces for p in combinations(f,2)}
bad = [mask(v for v in V if (nbr[v] & ~T).bit_count() < 3) for T in range(ALL+1)]
cut_gates = {}
for S in pairs:
    rest = ALL ^ S
    A = (rest-1) & rest
    while A:
        B = rest ^ A
        if not (A & bad[B] or B & bad[A]):
            q = ou[A] & iu[B]
            cut_gates[q] = cut_gates.get(q,False) or S in gates
        A = (A-1) & rest
mins = []
for q in sorted(cut_gates,key=lambda q:(q.bit_count(),q)):
    if not any((p & q) == p for p in mins):
        mins.append(q)
assert len(mins) == 42 and all(q.bit_count()==2 for q in mins)
partners = [set() for _ in arcs]
for q in mins:
    a,b = bits(q)
    partners[a].add(b)
    partners[b].add(a)
print("Minimal masks, by whether a face-gateway pair realizes the mask:",
      dict(Counter(cut_gates[q] for q in mins)), flush=True)

nv = len(arcs)
cnf = []
def fresh():
    global nv
    nv += 1
    return nv
def semideg(z):
    K = [j+1 for j in bits(z)]
    h = fresh()
    cnf.extend(map(list,combinations(K,len(K)-2)))
    cnf.extend([-h,*c] for c in combinations(K,len(K)-3))
    cnf.extend([h,*(-a for a in c)] for c in combinations(K,4))
    return h
O,I = list(map(semideg,out)),list(map(semideg,inc))
cnf.extend([O[v],I[v]] for v in V)
cnf.extend([j+1 for j in bits(q)] for q in mins)
R = []
groups = [[] for _ in range(4)]
for j,(u,v) in enumerate(arcs):
    r = fresh()
    L = [j+1,O[u],I[v],*(i+1 for i in sorted(partners[j]))]
    cnf.extend([-r,x] for x in L)
    cnf.append([r,*(-x for x in L)])
    R.append(r)
    groups[(max(u,v)-6)//3 if max(u,v)>=6 else 3].append(r)

# Recheck each two-arc lower bound before using it. Optimize the excess
# above those bounds, not three separate lobe optima assumed compatible.
def totalizer(L):
    global nv
    with ITotalizer(lits=L,ubound=len(L),top_id=nv) as t:
        cnf.extend(t.cnf.clauses)
        nv = t.top_id
        return list(t.rhs)
local = [totalizer(L) for L in groups[:3]]
with Glucose4(bootstrap_with=cnf) as s:
    assert s.solve()
    assert all(not s.solve(assumptions=[-t[1]]) for t in local)
extra = groups[3] + [x for t in local for x in t[2:]]
T = totalizer(extra)
# All index permutations are host automorphisms, so sort the lobe costs.
for a,b in zip(local,local[1:]):
    cnf.extend([-x,y] for x,y in zip(a,b))
with Glucose4(bootstrap_with=cnf) as s:
    for bound in range(len(T)+1):
        if s.solve(assumptions=[-T[bound]] if bound<len(T) else []):
            M = set(s.get_model())
            opt = 6+bound
            break
        print("UNSAT at total removable <=",6+bound,flush=True)
    else:
        raise AssertionError("no strong completion")
print("Sharp minimum number of removable arcs on the unrestricted host:",opt,flush=True)

D = [e for j,e in enumerate(arcs,1) if j in M]
adj = [mask(v for u,v in D if u==x) for x in V]
deg = [(sum(v==x for u,v in D),adj[x].bit_count()) for x in V]
def reach(u,S,skip=None):
    seen = front = 1 << u
    while front:
        z = 0
        for x in bits(front):
            z |= adj[x] & (~(1<<skip[1]) if skip and x==skip[0] else -1)
        front = z & ~seen & ~S
        seen |= front
    return seen
sets = [0]+[1<<v for v in V]+pairs
assert all(min(d)>=3 and max(d)>3 for d in deg)
assert all(reach(u,S)==(ALL^S) for S in sets for u in bits(ALL^S))
stats = [Counter() for _ in groups]
removed = []
for j,(u,v) in enumerate(arcs):
    if (u,v) not in D:
        continue
    ws = {S for S in sets if not S & ((1<<u)|(1<<v))
          and not reach(u,S,(u,v)) & (1<<v)}
    assert (not ws) == (R[j] in M)
    if not ws:
        removed.append((u,v))
    if deg[u][1]>3 and deg[v][0]>3:
        t = (max(u,v)-6)//3 if max(u,v)>=6 else 3
        stats[t]["heavy"] += 1
        stats[t]["gateway_pair"] += bool(ws & gates)
        stats[t]["only_other_separator"] += bool(ws and not (ws & gates))
        stats[t]["removable"] += not ws
assert len(removed) == opt
print("Direct reachability check: strong on all",len(sets),"vertex-deletion sets.")
print("Optimum example, out-neighbors in vertex order:",[list(bits(z)) for z in adj])
print("(in,out):",deg)
print("Heavy arcs by witness category, three lobes then core:",list(map(dict,stats)))
print("All removable arcs:",removed)
```
