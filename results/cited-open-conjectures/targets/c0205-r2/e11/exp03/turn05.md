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
for b in blocks:
    edges.update(tuple(sorted((b[i],b[j]))) for i,j in combinations(range(6),2)
                 if i%3 != j%3)
arcs = sorted(edges | {(v,u) for u,v in edges})
def mask(it):
    return sum(1 << x for x in it)
def bits(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b
def unions(row):
    a = [0]*(ALL+1)
    for z in range(1,ALL+1):
        b = z & -z
        a[z] = a[z^b] | row[b.bit_length()-1]
    return a
out = [mask(j for j,(u,v) in enumerate(arcs) if u==x) for x in V]
inc = [mask(j for j,(u,v) in enumerate(arcs) if v==x) for x in V]
nbr = [mask(v for u,v in arcs if u==x) for x in V]
ou,iu = map(unions,(out,inc))
bad = [mask(x for x in V if (nbr[x]&~T).bit_count()<3) for T in range(ALL+1)]
pairs = [mask(p) for p in combinations(V,2)]
gates = {mask(p) for f in faces for p in combinations(f,2)}
allcuts, gatecuts = set(),set()
for S in pairs:
    rest = ALL ^ S
    A = (rest-1)&rest
    while A:
        B = rest^A
        if not (A&bad[B] or B&bad[A]):
            q = ou[A]&iu[B]
            allcuts.add(q)
            if S in gates:
                gatecuts.add(q)
        A = (A-1)&rest
def minimal(qs):
    ans = []
    for q in sorted(qs,key=lambda q:(q.bit_count(),q)):
        if not any((p&q)==p for p in ans):
            ans.append(q)
    return ans
mins = minimal(allcuts)
gmins = minimal(gatecuts)
print("All-pair and gateway-pair minimal mask sizes:",
      [dict(sorted(Counter(q.bit_count() for q in qs).items())) for qs in (mins,gmins)],
      flush=True)
# A heavy arc e unique on Q must belong to EVERY mandatory submask of Q.
def witnesses(qs):
    W = [[] for _ in arcs]
    for q in qs:
        common = q
        for p in mins:
            if (p&q)==p:
                common &= p
        for j in bits(common):
            W[j].append(q^(1<<j))
    return W
W,G = witnesses(mins),witnesses(gmins)
for t,b in enumerate(blocks):
    f,z = set(b[:3]),set(b[3:])
    ent = {j for j,(u,v) in enumerate(arcs) if u in f and v in z}
    ex = {j for j,(u,v) in enumerate(arcs) if u in z and v in f}
    assert all(not W[j] for j,(u,v) in enumerate(arcs) if u in z and v in z)
    for J in (ent,ex):
        assert all(W[j] and all(q.bit_count()==1 and next(bits(q)) in J for q in W[j])
                   for j in J)
print("All three lobes: no internal heavy arc has a witness; each boundary partner"
      " lies in the same lobe and the same direction across its boundary.",flush=True)

cnf = []
nv = len(arcs)
def fresh():
    global nv
    nv += 1
    return nv
def semideg(z):
    E = [j+1 for j in bits(z)]
    h = fresh()
    cnf.extend(map(list,combinations(E,len(E)-2)))
    cnf.extend([-h,*c] for c in combinations(E,len(E)-3))
    cnf.extend([h,*(-a for a in c)] for c in combinations(E,4))
    return h
O,I = list(map(semideg,out)),list(map(semideg,inc))
cnf.extend([O[v],I[v]] for v in V)
cnf.extend([j+1 for j in bits(q)] for q in mins)
def AND(L):
    z = fresh()
    cnf.extend([-z,x] for x in L)
    cnf.append([z,*(-x for x in L)])
    return z
def OR(L):
    return -AND([-x for x in L])
def certs(ws):
    return [AND([j+1,O[u],I[v],
                 OR([AND([-(k+1) for k in bits(q)]) for q in ws[j]])])
            for j,(u,v) in enumerate(arcs)]
C = certs(W)
K = certs(G)
other = [AND([c,-g]) for c,g in zip(C,K)]
groups = [[j for j,(u,v) in enumerate(arcs)
           if ((max(u,v)-6)//3 if max(u,v)>=6 else 3)==t] for t in range(4)]
def totalizer(L):
    global nv
    with ITotalizer(lits=L,ubound=len(L),top_id=nv) as t:
        cnf.extend(t.cnf.clauses)
        nv = t.top_id
        return list(t.rhs)
# Maximize each metric separately by minimizing missed indicators.
metrics = [K,C,other]
tables = [[totalizer([-L[j] for j in J]) for J in groups] for L in metrics]
def maxcount(s,T,base=()):
    lo,hi = 0,len(T)
    while lo<hi:
        mid = (lo+hi)//2
        if s.solve(assumptions=[*base,-T[mid]]):
            hi = mid
        else:
            lo = mid+1
    A = [*base]+([-T[lo]] if lo<len(T) else [])
    assert s.solve(assumptions=A)
    return len(T)-lo,set(s.get_model())

sets = [0]+[1<<v for v in V]+pairs
def check(M):
    D = [e for j,e in enumerate(arcs,1) if j in M]
    adj = [mask(v for u,v in D if u==x) for x in V]
    deg = [(sum(v==x for u,v in D),adj[x].bit_count()) for x in V]
    assert all(min(d)>=3 and max(d)>3 for d in deg)
    def reach(u,S,skip=None):
        seen = front = 1<<u
        while front:
            N = 0
            for x in bits(front):
                N |= adj[x] & (~(1<<skip[1]) if skip and x==skip[0] else -1)
            front = N & ~seen & ~S
            seen |= front
        return seen
    assert all(reach(u,S)==(ALL^S) for S in sets for u in bits(ALL^S))
    H = gc = ac = 0
    for j,(u,v) in enumerate(arcs):
        heavy = (u,v) in D and deg[u][1]>3 and deg[v][0]>3
        ws = {S for S in sets if not S&((1<<u)|(1<<v)) and
              not reach(u,S,(u,v))&(1<<v)} if heavy else set()
        assert bool(ws)==(C[j] in M) and bool(ws&gates)==(K[j] in M)
        H += heavy
        gc += bool(ws&gates)
        ac += bool(ws)
    return H,gc,ac-gc,H-ac

for name,L,rows in zip(("gateway-certified","all critical heavy","only nongateway-certified"),
                       metrics,tables):
    with Glucose4(bootstrap_with=cnf) as s:
        maxima = [maxcount(s,t)[0] for t in rows]
    print(name,"individual maxima for lobes 0,1,2 and core:",maxima,flush=True)
    # The first |J|-max(J) misses per group are unavoidable. Optimize the
    # remaining misses across groups jointly, without assuming compatibility.
    extra = [v for J,t,cap in zip(groups,rows,maxima) for v in t[len(J)-cap:]]
    T = totalizer(extra)
    with Glucose4(bootstrap_with=cnf) as s:
        # Relabeling axes permutes the lobes; order their missed counts.
        for a,b in zip(rows[:2],rows[1:3]):
            for x,y in zip(a,b):
                s.add_clause([-x,y])
        value,M = maxcount(s,T)
        stats = check(M)
        assert value==sum(x in M for x in L)
        print(name,"sharp joint maximum:",value,
              "; direct check (heavy, gateway, only nongateway, removable):",stats,flush=True)
```
