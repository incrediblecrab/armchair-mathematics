```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np

start = time.monotonic()
pairs = list(it.permutations(range(4), 2))
P = np.array(pairs, dtype=np.int16)
pid = np.full((4, 4), -1, np.int16)
for k, (a, b) in enumerate(pairs):
    pid[a, b] = k
pw = 12 ** np.arange(4, -1, -1, dtype=np.int32)
z = np.arange(12**5, dtype=np.int32)
dig = ((z[:, None] // pw) % 12).astype(np.int16)
normal = []
for a, b in pairs:
    o = [a, b] + sorted(set(range(4)) - {a, b})
    normal.append([pid[o.index(x), o.index(y)] for x, y in pairs])
normal = np.array(normal, dtype=np.int16)
sw = [0, 1, 3, 2]
s = np.array([pid[sw[a], sw[b]] for a, b in pairs])
rep, rank = np.unique(np.minimum(z, s[dig] @ pw), return_inverse=True)
rank = rank.astype(np.int32)
row = np.column_stack((np.zeros(len(rep), np.int16), dig[rep]))
N = len(row)
def orb(d):
    t = normal[d[..., :1], d]
    return rank[t[..., 1:] @ pw]
assert N == 124432 and np.array_equal(orb(row), np.arange(N))

# A signature digit (a,m) fixes the inside colour a and permits either
# exterior colour outside {a,m}. All six choices are independent.
allow = np.array([[b for b in range(4) if b not in (a, m)] for a, m in pairs], np.int16)
def banned(x, a, d):
    assert x != a and x != d
    return d if a == d else 6 - x - a - d

K = nx.Graph([(0, 1)])
for w, (a, b) in enumerate([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4):
    K.add_edges_from([(a, w), (w, b)])
H = K.copy()
nx.add_cycle(H, range(9, 14))
hs = [(i, i+5) for i in range(4, 9)]
H.add_edges_from(hs)
J = nx.Graph()
for v in [(0, 1, 2), (5, 8, 9), (3, 6, 4, 7)]:
    nx.add_cycle(J, v)
js = [(0, 3), (1, 4), (2, 5), (6, 8), (7, 9)]
J.add_edges_from(js)
shores = []
for nm, g, es in [('H', H, hs), ('J', J, js)]:
    for cut in it.combinations(range(5), 3):
        q = g.copy()
        q.remove_edges_from(es[i] for i in cut)
        if nx.is_connected(q):
            shores.append((nm + ''.join(map(str, cut)), q))
for nm, g, v in [('PT', nx.cycle_graph(5), 0), ('K02T', K, 4), ('K23T', K, 8)]:
    q = g.copy()
    t = len(q)
    nx.add_cycle(q, [t, t+1, t+2])
    q.add_edge(v, t)
    shores.append((nm, q))

def signatures(g):
    n = len(g)
    adj = [sorted(g[v]) for v in range(n)]
    ports = [v for v in range(n) if len(adj[v]) == 2]
    triples = [set(s) for s in adj if len(s) == 3]
    order, used = [], set()
    while len(order) < n:
        def score(v):
            return (sum(v in s and s-{v} <= used for s in triples),
                    len(used.intersection(adj[v])), len(adj[v]), -v)
        v = max(set(range(n))-used, key=score)
        order.append(v)
        used.add(v)
    pos = {v: i for i,v in enumerate(order)}
    back = [[u for u in adj[v] if pos[u]<i] for i,v in enumerate(order)]
    chk = [[] for _ in order]
    for s in triples:
        chk[max(pos[v] for v in s)].append(tuple(s))
    col = [-1]*n
    sig = set()
    def dfs(i, hi):
        if i == n:
            sig.add(tuple(pid[col[v], banned(col[v], col[adj[v][0]], col[adj[v][1]])] for v in ports))
            return
        v = order[i]
        for x in range(min(hi+2, 4)):
            if any(col[u] == x for u in back[i]):
                continue
            col[v] = x
            if all(len({col[a],col[b],col[c]}) == 2 for a,b,c in chk[i]):
                dfs(i+1, max(x, hi))
    dfs(0, -1)
    return np.unique(orb(np.array(sorted(sig), dtype=np.int16)))

sig = [signatures(g) for _,g in shores]
nm = [s for s,_ in shores]
assert len(sig) == 21
# Each colour-pair row represented by a signature, in the *unreversed* order.
actual = np.array([[pid[a,b] for b in allow[k]] for k,(a,m) in enumerate(pairs)])
box = np.empty((64,N), dtype=np.int32)
for k,bits in enumerate(it.product(range(2),repeat=6)):
    box[k] = orb(actual[row, np.array(bits)[None,:]])
reverse = orb(pid[P[row,1], P[row,0]])
assert np.array_equal(reverse[reverse], np.arange(N))
right = np.zeros((len(sig), N), bool)
for h,u in enumerate(sig):
    right[h,reverse[box[:,u].ravel()]] = True
assert right.sum(1).tolist() == [37483,48513,34756,48513,39612,37196,37483,48378,39612,34756,9790,9790,10760,10760,9790,10760,10760,9790,4508,20856,22279]

# succ[r,k,q] is the new independent-choice signature from committing
# the two new inside colours. N denotes an illegal equal-colour rung.
ij = list(it.combinations(range(6),2))
succ = np.full((15,4,N), N, np.int32)
for r,(i,j) in enumerate(ij):
    for k,(u,v) in enumerate(it.product(range(2),repeat=2)):
        a,c = P[row[:,i],0],P[row[:,j],0]
        b,d = allow[row[:,i],u],allow[row[:,j],v]
        ok = b != d
        q = row[ok].copy()
        q[:,i] = pid[b[ok],np.where(a==d,d,6-b-a-d)[ok]]
        q[:,j] = pid[d[ok],np.where(c==b,b,6-d-c-b)[ok]]
        assert q.min()>=0
        succ[r,k,ok] = orb(q)
assert (succ<N).sum(axis=1).min() == 2
print("exact signature states",N,"left signature counts",list(map(len,sig)),
      "setup seconds",round(time.monotonic()-start,1),flush=True)

# For each fixed right shore take the greatest invariant of signatures that
# can close now AND have a surviving choice after every single rung. Winning
# here is stronger than needed: the next rung is known but the suffix is not.
win = np.zeros((21,N+1), bool)
initial = []
for h in range(21):
    w = np.r_[right[h,box].any(axis=0),False]
    initial.append(w.copy())
    sizes = [int(w.sum())]
    while True:
        t = w.copy()
        for sr in succ:
            np.logical_and(t[:-1], np.logical_or.reduce(w[sr],axis=0),out=t[:-1])
        if np.array_equal(t,w):
            break
        w = t
        sizes.append(int(w.sum()))
    win[h] = w
    print(nm[h],"greatest invariant:",sizes,flush=True)

# Check all actual left signatures, all port bijections, all fixed targets.
# Multiple initial signatures may be tried; one winning signature is enough.
counts = np.zeros((21,21),np.int32)
mins = np.full((21,21), N+1, np.int32)
fails = Counter()
ex = []
perms = list(it.permutations(range(6)))
for l,ids in enumerate(sig):
    d = row[ids]
    for p in perms:
        q = orb(d[:,p])
        n = win[:,q].sum(axis=1)
        mins[l] = np.minimum(mins[l], n)
        counts[l] += n != 0
        for h in np.flatnonzero(n == 0):
            fails[nm[h]] += 1
            if len(ex)<4:
                ex.append((nm[l],p,nm[h],len(ids),int(initial[h][q].sum())))
print("certified arbitrary-length joins",int(counts.sum()),"/",21*21*720,
      "min winning signatures",int(mins.min()),"failures by target",dict(fails),
      "examples of strategy failure (not graph failures)",ex,
      "elapsed",round(time.monotonic()-start,2),flush=True)
```
