```python
from itertools import product, permutations, combinations
from collections import Counter
import random
import numpy as np
import networkx as nx

# Nodes: rows 0..2, columns 3..6, source 7, sink 8.
# Capacities: seven basis multiplicities, then twelve edges in row-major order.
arcs = [(7,i) for i in range(3)] + [(j,8) for j in range(3,7)]
arcs += [(i,j) for i in range(3) for j in range(3,7)]
U = np.array([[(m >> i) & 1 for i in range(9)] for m in range(512)], dtype=int)
D = np.array([U[:,u]*(1-U[:,v]) for u,v in arcs]).T.copy()
H = np.array([h for h in product(*map(range, (4,4,4,3,3,3,3)))
              if (7+sum(h)) % 3 == 0], dtype=int)
M = (7 + H.sum(axis=1)) // 3
# Hoffman's inequality for cut U: D[U] @ capacities >= q * R[U,h].
R = np.array([U[:,v]-U[:,u] for u,v in arcs[:7]]).T @ H.T
R += (U[:,7]-U[:,8])[:,None] * M
size = D.sum(axis=1)
valid = np.flatnonzero((R <= np.maximum(0,size-1)[:,None]).all(axis=0))
R1 = R[:,valid]
active = R1.max(axis=1) > 0
A = D[active]
B = R1[active]
top = B.max(axis=1)
def pack(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")
lookup = [[pack(row <= t) for t in range(int(mx)+1)] for row,mx in zip(B,top)]
allbits = (1 << len(valid))-1
def feasible(floors):
    bits = allbits
    for table,t in zip(lookup, np.minimum(floors,top).tolist()):
        bits &= table[t]
        if not bits:
            break
    return bits

def failure(q,c):
    cuts = D @ c
    bad = cuts[:,None] < q*R
    assert bad.any(axis=0).all()
    uncovered = np.ones(len(H),dtype=bool)
    cert = []
    while uncovered.any():
        i = int(np.argmax(bad[:,uncovered].sum(axis=1)))
        cert.append((i,int(cuts[i])))
        uncovered &= ~bad[i]
    print("COUNTEREXAMPLE q, capacities, covering (9-bit cut mask, outgoing capacity):",
          q,list(map(int,c)),cert,flush=True)
    raise SystemExit

def witness(q,c,bits):
    idx = valid[(bits & -bits).bit_length()-1]
    h,m = H[idx],int(M[idx])
    edges = arcs+[(8,7)]
    lo = [q*int(x) for x in h]+[0]*12+[q*m]
    cap = list(map(int,c))+[0]
    demand = [0]*9
    G = nx.DiGraph()
    for (u,v),l,z in zip(edges,lo,cap):
        demand[u] += l
        demand[v] -= l
        G.add_edge(u,v,capacity=z,weight=0)
    for i,d in enumerate(demand):
        G.nodes[i]["demand"] = d
    _,f = nx.network_simplex(G)
    x = [f[u][v] for u,v in arcs]
    deg = [0]*7
    for (i,j),n in zip(arcs[7:],x[7:]):
        deg[i] += n
        deg[j] += n
    assert sum(x)==7*q and all(0<=n<=z for n,z in zip(x,c))
    assert all(deg[i]-x[i]==q*h[i] for i in range(7))
    return list(map(int,h)),x

P = []
for r in permutations(range(3)):
    for s in permutations(range(4)):
        P.append(r+tuple(3+j for j in s)+tuple(7+4*i+j for i in r for j in s))
def orbit(c):
    return {tuple(c[j] for j in p) for p in P}

def vertices(q):
    seen = set()
    for zeros in combinations(range(19),4):
        base = [0 if i in zeros else q-1 for i in range(19)]
        for j in ([None] if q==8 else (i for i in range(19) if base[i])):
            c = base.copy()
            if j is not None:
                c[j] = 7
            t = tuple(c)
            if t not in seen:
                o = orbit(t)
                seen.update(o)
                yield c,len(o)

print("integral-M carries, globally possible carries, active cuts:",len(H),len(valid),len(A))
rng = random.Random(731904)
for q in (8,16):
    hist = Counter()
    reps = 0
    best = None
    for c,n in vertices(q):
        assert sum(c)==14*q-7
        bits = feasible((A@c)//q)
        if not bits:
            failure(q,c)
        k = bits.bit_count()
        hist[k] += n
        reps += 1
        if best is None or k<best[0]:
            best = (k,c,bits)
    k,c,bits = best
    print("vertices q, orbits, labeled, feasible-carry min/max, number attaining min:",
          q,reps,sum(hist.values()),k,max(hist),hist[k])
    print("minimum example, carry, selected multiplicities:",c,*witness(q,c,bits))

    # Stronger test: for each allowed support, does ONE carry work for EVERY
    # capacity allocation on it? Each cut minimum below is attained exactly.
    for z in range(5):
        seen = set()
        covered = total = 0
        mins = []
        for zs in combinations(range(19),z):
            s = tuple(int(i not in zs) for i in range(19))
            if s in seen:
                continue
            o = orbit(s)
            seen.update(o)
            outside = (19-z) - A@s
            floors = np.maximum(0,14*q-7-(q-1)*outside)//q
            n = feasible(floors).bit_count()
            mins.append(n)
            total += len(o)
            if n:
                covered += len(o)
        print("common-carry test q, specified zeros, labeled masks covered/total, min/max common carries:",
              q,z,covered,total,min(mins),max(mins))

    # Search interior allocations by capacity transfers, favoring fewer carries.
    trials = 0
    record = (k,c.copy())
    for restart in range(50):
        cur = record[1].copy() if restart%2==0 else rng.sample(c,len(c))
        score = feasible((A@cur)//q).bit_count()
        for step in range(180):
            i,j = rng.sample(range(19),2)
            limit = min(cur[i],q-1-cur[j])
            if not limit:
                continue
            d = rng.randint(1,limit)
            cur[i] -= d
            cur[j] += d
            bits = feasible((A@cur)//q)
            trials += 1
            if not bits:
                failure(q,cur)
            n = bits.bit_count()
            if n<record[0]:
                record = (n,cur.copy())
            if n<=score or rng.randrange(12)==0:
                score = n
            else:
                cur[i] += d
                cur[j] -= d
    print("transfer search q, allocations tested, minimum feasible carries, capacities:",
          q,trials,*record,flush=True)
```
