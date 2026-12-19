```python
from itertools import combinations as C, combinations_with_replacement as CR
from collections import Counter
import networkx as nx

# Self-contained: no files or imports from previous runs.
# Determine the minimum blue-edge count on a 12-vertex red-triangle-free
# AP6-free set. Then use it to test the red prefix forced by a large a.
def cap(n):
    return sum(n-i for i in range(1,5))

assert 13 * (12-5) > 2 * cap(13)
print("13-vertex red-triangle-free obstruction:", 13*7, ">", 2*cap(13), flush=True)

P = tuple(C(range(12),2))
def mask_of(adj):
    return sum(1 << k for k,(i,j) in enumerate(P) if adj[i] >> j & 1)

def direct(mask):
    red = {p for k,p in enumerate(P) if mask >> k & 1}
    return (sum(all(p in red for p in C(s,2)) for s in C(range(12),3)),
            sum(not ({(x,f),(b,f),(b,e),(c,e),(c,d)} & red)
                for x,b,c,d,e,f in C(range(12),6)))

seed = int("55295ebbc1a0570",16)
assert direct(seed) == (0,0)
print("12-vertex upper certificate for minimum blue edges:",
      66-seed.bit_count(), hex(seed), direct(seed), flush=True)

# If blue edges <=37, red edges >=29. Maximum red degree is 5
# (the red neighbours are a blue clique). The sum of the deficits
# 5-d_red(v) is therefore <=2. Red cannot be bipartite, since each
# independent part has size <=5. A shortest odd cycle is induced;
# each outside vertex has <=2 neighbours on it (three create a
# shorter odd cycle via an odd gap). Thus its degree sum is <=24,
# whereas a cycle of length >=7 has degree sum >=35-2. Fix a C5.
# Its five vertices have degree sum >=23, so the seven outside
# vertices send >=13 edges to it. All have two cycle neighbours
# except possibly one with a single neighbour.
cyc = tuple(range(5))
types = sorted([1<<i for i in cyc] +
               [(1<<i)|(1<<j) for i,j in C(cyc,2) if j-i not in (1,4)])
maps = [[(i*s+t)%5 for i in cyc] for s in (-1,1) for t in cyc]
images = [{m:sum(1<<p[i] for i in cyc if m>>i&1) for m in types}
          for p in maps]

def independent(A, avail, k):
    if k == 0:
        return True
    while avail.bit_count() >= k:
        v = avail & -avail
        avail ^= v
        if independent(A, avail & ~A[v.bit_length()-1], k-1):
            return True
    return False

reps = {}
stats = Counter()
for ms in CR(types,7):
    cross = sum(m.bit_count() for m in ms)
    if cross < 13 or any(tuple(sorted(g[m] for m in ms)) < ms for g in images):
        continue
    A = [0]*12
    def add(i,j):
        A[i] |= 1<<j
        A[j] |= 1<<i
    for i in cyc:
        add(i,(i+1)%5)
    for i,m in enumerate(ms,5):
        for j in cyc:
            if m>>j&1:
                add(i,j)
    if max(x.bit_count() for x in A)>5:
        continue
    possible = [(i,j) for i,j in C(range(5,12),2) if not (A[i]&A[j])]
    for ned in (29,30):
        need = ned-5-cross
        for edges in C(possible,need):
            B = A.copy()
            for i,j in edges:
                if B[i]&B[j] or B[i].bit_count()==5 or B[j].bit_count()==5:
                    break
                B[i] |= 1<<j
                B[j] |= 1<<i
            else:
                if independent(B,(1<<12)-1,6):
                    continue
                stats[ned] += 1
                G = nx.Graph()
                G.add_nodes_from(range(12))
                G.add_edges_from((i,j) for i,j in P if B[i]>>j&1)
                sig = ned,tuple(sorted(v.bit_count() for v in B))
                bucket = reps.setdefault(sig,[])
                if not any(nx.is_isomorphic(G,H) for H,_ in bucket):
                    bucket.append((G,B))
print("dense red candidates before isomorphism reduction",dict(stats),
      "representatives",sum(map(len,reps.values())),flush=True)

# Append vertices in order. S = prefix positions c with a later blue
# neighbour d; T = positions b already starting a blue b,e,c,d.
# At a new maximum f, B contains its blue neighbours in prefix order.
# Precisely the positions in B other than its first can be b in x,f,b.
def order_count(A):
    older_twins = [sum(1<<u for u in range(v)
                       if not ((A[u]^A[v]) & ~((1<<u)|(1<<v))))
                   for v in range(12)]
    count = nodes = 0
    witness = None
    def rec(remaining, order, pred, S, T):
        nonlocal count,nodes,witness
        nodes += 1
        if not remaining:
            count += 1
            if witness is None:
                witness = sum(1<<k for k,(i,j) in enumerate(P)
                              if A[order[i]]>>order[j]&1)
                assert direct(witness)==(0,0)
            return
        todo = remaining
        bit = 1<<len(order)
        while todo:
            vb = todo & -todo
            todo ^= vb
            v = vb.bit_length()-1
            if older_twins[v] & remaining:
                continue
            B = pred[v]
            if T & (B & (B-1)):
                continue
            q = (S&B).bit_length()
            newT = T | (B & ((1<<(q-1))-1)) if q else T
            rem = remaining ^ vb
            p = pred.copy()
            upd = rem & ~A[v]
            while upd:
                u = upd & -upd
                upd ^= u
                p[u.bit_length()-1] |= bit
            rec(rem,order+(v,),p,S|B,newT)
    rec((1<<12)-1,(),[0]*12,0,0)
    return count,nodes,witness

lb = 66-seed.bit_count()
for sig,bucket in sorted(reps.items()):
    for _,A in bucket:
        count,nodes,w = order_count(A)
        print("representative",hex(mask_of(A)),"red edges",sig[0],
              "DFS nodes",nodes,"avoiding orders modulo twins",count,
              "witness",None if w is None else hex(w),flush=True)
        if count:
            lb = min(lb,66-sig[0])
print("exact minimum blue edges on avoiding 12 (red K3 / blue AP6):",lb,flush=True)

# If 19 vertices avoid red K4 / blue AP6, their minimum blue degree
# is >=6 by the 13-vertex obstruction, and <=6 by the peeling cap.
# At a degree-6 vertex take H=its 6 blue neighbours, R=its 12 red
# neighbours. H has no blue K5 or red K4, and R has >=lb blue edges.
# For i in H, z_i counts blue edges to R. A red clique S in H has
# at least 12-sum_{i in S} z_i common red neighbours in R, in
# addition to its common red neighbours in H.
assert 2*cap(19)<19*7
def relax(L):
    surviving = []
    tested = 0
    for idx,H in enumerate(nx.graph_atlas_g()):
        if len(H)!=6:
            continue
        red = nx.complement(H)
        if max(map(len,nx.find_cliques(H)))>=5 or max(map(len,nx.find_cliques(red)))>=4:
            continue
        tested += 1
        budget = cap(19)-6-L-H.number_of_edges()
        tests = [[] for _ in range(6)]
        for size,bound in ((1,12),(2,5),(3,0)):
            for s in C(range(6),size):
                if all(red.has_edge(i,j) for i,j in C(s,2)):
                    h = sum(all(red.has_edge(i,j) for i in s) for j in range(6))
                    tests[max(s)].append((s,12+h-bound))
        def dfs(z,left):
            i = len(z)
            if i==6:
                return tuple(z)
            low = max([0]+[k-sum(z[j] for j in s if j<i) for s,k in tests[i]])
            for t in range(low,min(12,left)+1):
                ans = dfs(z+[t],left-t)
                if ans is not None:
                    return ans
        z = dfs([],budget)
        if z is not None:
            surviving.append((idx,budget,z))
    return tested,surviving
for L in range(36,lb+1):
    tested,live = relax(L)
    print("19-vertex degree test: L",L,"types tested",tested,
          "surviving",len(live),live,flush=True)
if not live:
    print("Endpoint cases a=20,21,22,23,24 excluded: 1..19 are red to 25.",
          flush=True)
else:
    assert 21*(20-12)>2*cap(21)
    print("Endpoint cases a=22,23,24 excluded: 1..21 are red to 25.",
          flush=True)
```
