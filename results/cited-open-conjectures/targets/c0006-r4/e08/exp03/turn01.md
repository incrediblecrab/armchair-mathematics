```python
from itertools import combinations
from math import comb
from random import Random
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose3, Minisat22

MASK = 0x154e3c507c7f0fc1fe1ff0ffc3ff87ff87ffc3fff8fffc1fffe1ffff05ffffd7ffff7fffe82ffffe3ffff40
G = [[0] * 27 for _ in range(27)]
for h, (i, j) in enumerate(combinations(range(27), 2)):
    G[i][j] = G[j][i] = (MASK >> h) & 1

def direct(g, ell):
    n = len(g)
    red = sum(g[a][b] and g[b][c] and g[c][d] and g[d][e] and g[e][f] and g[f][a]
              for a,b,c,d,e,f in combinations(range(n), 6))
    if ell == 7:
        blue = sum(not (g[a][h] or g[b][h] or g[b][f] or g[c][f] or g[c][e] or g[d][e])
                   for a,b,c,d,e,f,h in combinations(range(n), 7))
    else:
        blue = sum(not (g[a][f] or g[b][f] or g[b][e] or g[c][e] or g[c][d])
                   for a,b,c,d,e,f in combinations(range(n), 6))
    return red, blue

assert direct(G, 6) == (0, 0)
print("Source verified:", comb(27,6), "tuples per target; zero copies of each.", flush=True)

def interval(start, size):
    return [r[start:start+size] for r in G[start:start+size]]

def endpoints(g, size):
    return sorted({(t[0], t[-1]) for t in combinations(range(len(g)), size)
                   if all(g[i][j] for i,j in zip(t,t[1:]))})

walk = (0,6,1,5,2,4,3)
edges = tuple(zip(walk, walk[1:]))

def path_groups(L, R):
    groups = []
    for s in range(1,7):
        cross = [(min(i,j), max(i,j)) for i,j in edges if min(i,j)<s<=max(i,j)]
        lpos = sorted({i for i,j in cross})
        rpos = sorted({j for i,j in cross}, reverse=True)
        li = [(i,j) for i,j in edges if max(i,j)<s]
        ri = [(i-s,j-s) for i,j in edges if min(i,j)>=s]
        # An exposed prefix is retained iff at least one choice of the hidden
        # vertices realizes all its internal blue edges.
        ls = sorted({tuple(t[i] for i in lpos) for t in combinations(range(len(L)),s)
                     if all(not L[t[i]][t[j]] for i,j in li)})
        rs = sorted({tuple(t[j-s] for j in rpos) for t in combinations(range(len(R)),7-s)
                     if all(not R[t[i]][t[j]] for i,j in ri)})
        shape = [(lpos.index(i),rpos.index(j)) for i,j in cross]
        groups.append((shape,ls,rs))
    return sorted(groups, key=lambda group: len(group[0]))

def audit(clauses, trace):
    additions = 0
    digest = sha256()
    with Minisat22(bootstrap_with=clauses) as ck:
        for line in list(trace) + ["0"]:
            if line.startswith("d"):
                continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            ok, _ = ck.propagate(assumptions=[-x for x in c])
            if ok:
                return ("RUP check failed", additions, c)
            additions += 1
            digest.update((" ".join(map(str,c))+" 0\n").encode())
            if not c:
                return ("RUP through empty", additions, digest.hexdigest())
            ck.add_clause(c)

def search(left_start, right_start, nr):
    nl = 16
    L, R = interval(left_start-1,nl), interval(right_start-1,nr)
    vid = lambda i,j: 1+i*nr+j
    negative = set()
    for s in range(1,6):
        right = endpoints(R,6-s)
        for a,b in endpoints(L,s):
            for c,d in right:
                negative.add(tuple(sorted((-vid(a,d),-vid(b,c)))))
    groups = path_groups(L,R)
    clauses = sorted(negative)
    for shape,ls,rs in groups:
        if len(shape) <= 3:
            clauses.extend(tuple(vid(l[u],r[v]) for u,v in shape) for l in ls for r in rs)
    print("CASE (1-based starts,L length,R length)", (left_start,right_start,nl,nr),
          "red binary clauses",len(negative),"blue clauses by width",
          [len(ls)*len(rs) for _,ls,rs in groups],flush=True)

    # For long clauses separate only violated ones. Bit t denotes the t-th
    # right tuple; intersections test the exact cross edges in path order.
    big = []
    for shape,ls,rs in groups:
        if len(shape)<=3 or not rs or not ls:
            continue
        masks = [[0]*nr for _ in rs[0]]
        for k,r in enumerate(rs):
            for v,j in enumerate(r):
                masks[v][j] |= 1<<k
        big.append((shape,ls,rs,masks))
    rng = Random(60607)
    with Glucose3(bootstrap_with=clauses, with_proof=True) as sat:
        for iteration in range(501):
            if not sat.solve():
                print("UNSAT","round",iteration,"tuple clauses",len(clauses),
                      audit(clauses,sat.get_proof()),flush=True)
                return False
            red = {x for x in sat.get_model() if x>0}
            new = []
            for shape,ls,rs,masks in big:
                bs = [[[j for j in range(nr) if vid(i,j) not in red] for i in range(nl)]][0]
                allow = [[sum(m[j] for j in bs[i]) for i in range(nl)] for m in masks]
                rng.shuffle(ls)
                count = 0
                for l in ls:
                    hits = (1<<len(rs))-1
                    for u,v in shape:
                        hits &= allow[v][l[u]]
                    if not hits:
                        continue
                    pivot = rng.randrange(len(rs))
                    high = hits >> pivot
                    take = 0
                    while hits and take < 6:
                        if high:
                            bit = high & -high
                            idx = pivot + bit.bit_length()-1
                            high ^= bit
                        else:
                            idx = (hits & -hits).bit_length()-1
                        hits ^= 1<<idx
                        r = rs[idx]
                        new.append(tuple(vid(l[u],r[v]) for u,v in shape))
                        take += 1
                    count += take
                    if count >= 700:
                        break
            if not new:
                n = nl+nr
                g = [[0]*n for _ in range(n)]
                for i,j in combinations(range(n),2):
                    g[i][j] = g[j][i] = (L[i][j] if j<nl else R[i-nl][j-nl]
                                          if i>=nl else int(vid(i,j-nl) in red))
                counts = direct(g,7)
                assert counts == (0,0)
                full = sum(g[i][j]<<k for k,(i,j) in enumerate(combinations(range(n),2)))
                cross = sum(1<<(x-1) for x in red if x<=nl*nr)
                print("SAT",n,"round",iteration,"cross row-major mask",hex(cross),
                      "full lex mask",hex(full),"direct counts",counts,
                      "tuples checked",comb(n,6),comb(n,7),flush=True)
                return True
            for c in new:
                sat.add_clause(c)
            clauses.extend(new)
    print("UNRESOLVED: separation round cap",flush=True)
    return None

start = monotonic()
for x,y,nr in [(1,11,17),(12,1,17),(6,6,17),(7,6,17),
               (1,12,16),(12,1,16),(6,6,16),(7,7,16)]:
    if monotonic()-start>235:
        print("Stopped between cases at time guard.",flush=True)
        break
    if search(x,y,nr) and nr==17:
        break
```
