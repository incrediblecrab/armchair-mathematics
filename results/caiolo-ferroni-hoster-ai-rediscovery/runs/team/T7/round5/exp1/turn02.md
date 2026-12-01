```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix

edges = list(combinations(range(7), 2))
ei = {e:i for i,e in enumerate(edges)}
P = [()]
for i in range(7):
    v = 1 << i
    P = [p for a in P for p in [a+(v,)] +
         [a[:j]+(a[j]|v,)+a[j+1:] for j in range(len(a))]]
P.sort(key=lambda p:-len(p))
assert len(P) == 877
mask = np.array([sum(1 << k for k,(u,v) in enumerate(edges)
                     if any((b >> u) & (b >> v) & 1 for b in p)) for p in P])
rank = np.array([7-len(p) for p in P])
atlas = nx.graph_atlas_g()

def weights(k):
    w = np.zeros((1 << k,3), dtype=np.int64)
    for s in range(16):
        if s & (s << 1): continue
        d = ((1 << k)-1) ^ s
        t = d
        while True:
            w[t,s.bit_count()] += (-1)**((d^t).bit_count())
            if not t: break
            t = (t-1) & d
    return w

W4, W5 = weights(4), weights(5)
fail_types, fail_ranks, dp_hist = Counter(), Counter(), Counter()
cert_max = (-10**20,None)
global9 = (-10**20,None)
joint_extreme_graphs = joint_extreme_pairs = 0
joint_example = None
max_simultaneous = -1
simultaneous_example = None
graphcount = paircount = 0

def blocks(index):
    return tuple(tuple(i for i in range(7) if b & (1 << i)) for b in P[index])

for gi,g in enumerate(atlas):
    if len(g) != 7 or not nx.is_connected(g): continue
    gm = sum(1 << ei[tuple(sorted(e))] for e in g.edges())
    neighbor = [sum(1 << j for j in g[i]) for i in range(7)]
    conn = [False]*128
    for b in range(1,128):
        reached = frontier = b & -b
        while frontier:
            u = frontier & -frontier
            new = neighbor[u.bit_length()-1] & b & ~reached
            reached |= new
            frontier = (frontier^u) | new
        conn[b] = reached == b
    ids = np.array([i for i,p in enumerate(P) if all(conn[b] for b in p)])
    E = mask[ids] & gm
    r = rank[ids]
    hs = np.flatnonzero(r == 5)
    if max(int(E[h]).bit_count() for h in hs) < 9: continue
    graphcount += 1
    n = len(ids)
    le = (E[:,None] & E[None,:]) == E[:,None]
    levels = [np.flatnonzero(r == j) for j in range(7)]
    U = csr_matrix(le.astype(np.int64))
    Z = U.T.tocsr()
    ends = np.zeros((n,32),dtype=np.int64)
    ends[0,0] = 1
    for j in range(1,6):
        b = 1 << (j-1)
        ends[levels[j],b:2*b] = Z[levels[j]] @ ends[:,:b]
    a,b,c = full = tuple(map(int,ends.sum(axis=0) @ W5))
    val9 = 81*a-9*b+c
    if val9 > global9[0]: global9 = (val9,(gi,full))
    # Independent prefix filtering: invert zeta downwards from all H,
    # then use -sum_{X<=Y<H} mu(Y,H) c_T(Y).
    mu = np.zeros((n,len(hs)), dtype=np.int64)
    mu[hs,np.arange(len(hs))] = 1
    for j in range(4,-1,-1):
        mu[levels[j]] = -(U[levels[j]] @ mu)
    assert np.array_equal(U @ mu, np.eye(n,dtype=np.int64)[:,hs])
    ct = Z @ (ends[:,:16] @ W4)
    mu[hs] = 0
    S = (U @ (-mu[:,:,None]*ct[:,None,:]).reshape(n,-1)).reshape(n,len(hs),3)
    A,B,C = S.transpose(2,0,1)
    contained = le[:,hs]
    nz = S.any(axis=2)
    assert np.all(S >= 0) and np.all(~nz | contained)
    assert np.count_nonzero(contained & ~nz) == len(hs)
    paircount += int(contained.sum())
    score = 625*A-75*B+9*C
    high = int(score[nz].max())
    if high > cert_max[0]:
        x,k = np.argwhere(nz & (score == high))[0]
        cert_max = (high,(gi,blocks(ids[hs[k]]),blocks(ids[x]),tuple(map(int,S[x,k]))))
    failed = nz & (81*A-9*B+C >= 0)
    for x,k in np.argwhere(failed):
        fail_types[tuple(map(int,S[x,k]))] += 1
        fail_ranks[int(r[x])] += 1

    def compatible(x,k,y,l):
        if k == l: return False
        if x == y: return bool(gm & ~int(E[hs[k]] | E[hs[l]]))
        if le[x,y]: return not contained[y,k]
        if le[y,x]: return not contained[x,l]
        return False

    def hx(x,k):
        return (blocks(ids[hs[k]]),blocks(ids[x]),tuple(map(int,S[x,k])))

    lower = np.argwhere((A > 0) & (1114*A == 120*B) & (867*A == 120*C))
    if len(lower):
        upper = np.argwhere(nz & (64*A-8*B+C == 0) & (C > 4*B))
        count = 0
        for x,k in lower:
            for y,l in upper:
                if compatible(x,k,y,l):
                    count += 1
                    if joint_example is None:
                        joint_example = (gi,sorted(g.edges()),full,hx(x,k),hx(y,l))
        joint_extreme_graphs += bool(count)
        joint_extreme_pairs += count

    if not failed.any():
        dp_hist[0] += 1
        continue
    # Charge each failed H exactly on the cover where the prefix leaves H.
    dp = [0]*n
    pred = [-1]*n
    for j in range(1,7):
        for y in levels[j]:
            prev = levels[j-1][le[levels[j-1],y]]
            gains = np.count_nonzero(failed[prev] & ~contained[y],axis=1)
            dp[y],pred[y] = max((dp[x]+int(w),int(x)) for x,w in zip(prev,gains))
    value = dp[-1]
    dp_hist[value] += 1
    if value > max_simultaneous:
        max_simultaneous = value
        chain = [n-1]
        while chain[-1]: chain.append(pred[chain[-1]])
        chain.reverse()
        basis = [edges[(int(E[y]^E[x]) & -int(E[y]^E[x])).bit_length()-1]
                 for x,y in zip(chain,chain[1:])]
        realized = [hx(x,k) for x,y in zip(chain,chain[1:])
                    for k in np.flatnonzero(failed[x] & ~contained[y])]
        simultaneous_example = (gi,sorted(g.edges()),basis,realized,full)
    if len(g.edges()) == 21:
        print("K7: maximum simultaneous -1/9 failures, full G:",value,full)

print("graphs, comparable HX:",graphcount,paircount)
print("maximum 625 S(-3/25) over nonzero summands:",cert_max)
print("maximum 81 G(-1/9) over full polynomials:",global9)
print("-1/9 failed triples with multiplicities:",sorted(fail_types.items()))
print("prefix ranks of -1/9 failures:",sorted(fail_ranks.items()))
print("max simultaneously failing H per graph, histogram:",sorted(dp_hist.items()))
print("witness: atlas, graph, first six edges in order, failed HX, full G:",simultaneous_example)
print("graphs and realizable pairs attaining both sharp interval endpoints:",joint_extreme_graphs,joint_extreme_pairs)
print("first such witness:",joint_example)
```
