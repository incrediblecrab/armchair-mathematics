```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

F = range(5)
V = range(50)
U = (1 << 50) - 1
N = 1 << 20
pairs = [(i,h) for i in F for h in F if i != h]
flag = {p: 1 << s for s,p in enumerate(pairs)}
bit = [1 << x for x in V]
row = [31 << (5*t) for t in range(10)]
base = [(row[x//5 % 5] | row[5+x//5 % 5]) ^ bit[x] for x in V]
flips = []
for i,h in pairs:
    changes = []
    for j in F:
        x, y = 5*i+j, 25+5*h+(j+i*h)%5
        base[x] |= bit[y]
        base[y] |= bit[x]
        changes.extend(((x,row[5+h]), (y,row[i])))
    flips.append(changes)

def graph(m):
    adj = base.copy()
    while m:
        b = m & -m
        m ^= b
        for x,s in flips[b.bit_length()-1]:
            adj[x] ^= s
    return adj

def closed_union(adj, cops):
    s = 0
    for x in cops:
        s |= bit[x] | adj[x]
    return s

# A complemented i->e and e->h with i,e,h distinct suffice for
# domination: occupy all cliques but e, and explicitly cover both halves of e.
rest = np.arange(N, dtype=np.uint32)
local_dom_certificates = 0
for i,e,h in permutations(F,3):
    a,b = sorted(set(F)-{i,e,h})
    required = flag[i,e] | flag[e,h]
    for s in (0,1):
        for t in (0,1):
            m = required | s*flag[a,e] | t*flag[e,b]
            cops = (5*i, 5*a+(i*e-a*e+s)%5,
                    25+5*h, 25+5*b+(-e*h+e*b+t)%5)
            adj = graph(m)
            assert closed_union(adj,cops) == U
            assert (adj[cops[0]] | adj[cops[1]]) & row[5+e] == row[5+e]
            assert (adj[cops[2]] | adj[cops[3]]) & row[e] == row[e]
            local_dom_certificates += 1
    rest = rest[(rest & required) != required]

# Independently exhaust four-sets on all matrices without this certificate.
def translate(s,d):
    return tuple(sorted(x-x%5+(x%5+d)%5 for x in s))

reps = [s for s in combinations(V,4)
        if s[0]%5 == 0 and all(s <= translate(s,d) for d in range(1,5))]
assert len(reps)*5 == 230300
a,b,c,d = np.asarray(reps, dtype=np.intp).T
extra = []
for m in rest.tolist():
    adj = graph(m)
    cl = np.array([adj[x] | bit[x] for x in V], dtype=np.uint64)
    hits = np.flatnonzero((cl[a] | cl[b] | cl[c] | cl[d]) == U)
    if hits.size:
        extra.append((m,reps[int(hits[0])]))
print("20-bit matrices, local domination certificates:", N, local_dom_certificates)
print("dom4 by directed two-path, additional dom4, no dom4:",
      N-len(rest), len(extra), len(rest)-len(extra))
print("additional examples:", extra[:3], flush=True)

def find_path(adj, rows):
    allowed = sum(row[t] for t in rows)
    def dfs(v, avail, path):
        if len(path) == 7:
            return path
        cand = adj[v] & avail
        later = avail & ~(adj[v] | bit[v])
        while cand:
            b = cand & -cand
            cand ^= b
            u = b.bit_length()-1
            q = dfs(u, later, path+(u,))
            if q is not None:
                return q
    for t in rows:
        v = 5*t
        q = dfs(v, allowed ^ bit[v], (v,))
        if q is not None:
            return q

def witness_mask(q, adj):
    assert len(set(q)) == 7
    mask = 0
    for a,b in combinations(range(7),2):
        x,y = q[a],q[b]
        assert bool(adj[x] & bit[y]) == (b == a+1)
        x,y = sorted((x,y))
        if x < 25 <= y and x//5 != (y-25)//5:
            mask |= flag[x//5,(y-25)//5]
    return mask

def active(rows):
    return sum(flag[i,h] for i,h in pairs if i in rows and 5+h in rows)

# First try to certify *all* matrices using just cliques 0,1,2,3.
# A witness's cylinder fixes every variable appearing anywhere in its 21 pairs.
four = [0,1,2,3,5,6,7,8]
scope = active(four)
sub = [0]
for f in flag.values():
    if f & scope:
        sub += [m|f for m in sub]
remaining = np.array(sorted(sub), dtype=np.uint32)
assert remaining.size == 4096
certs = []
rows = [0,1,7,8]
for addition in (None,5,2,6,3):
    if addition is not None:
        rows.append(addition)
    used = active(rows)
    todo = remaining
    old = len(certs)
    while todo.size:
        m = int(todo[0])
        adj = graph(m)
        q = find_path(adj, rows)
        if q is None:
            todo = todo[(todo & used) != (m & used)]
        else:
            s = witness_mask(q, adj)
            assert (s & ~used) == 0
            certs.append((s,m&s,q))
            remaining = remaining[(remaining & s) != (m & s)]
            todo = todo[(todo & s) != (m & s)]
    print("allowed half-rows, fresh P7 certificates, 12-bit masks left:",
          rows, len(certs)-old, len(remaining), flush=True)
    if not remaining.size:
        break

print("20-bit matrices covered by four-clique P7 certificates:",
      N - len(remaining)*(N//4096))
print("certificate histogram by number of fixed bits:",
      dict(sorted(Counter(s.bit_count() for s,_,_ in certs).items())))
if len(certs) <= 24:
    print("certificates (mask, required value, ordered path):", certs)
for m in (0,N-1):
    adj = graph(m)
    q = find_path(adj, list(range(10)))
    print("uniform matrix", m, "P7:", q,
          "fixed bits:", witness_mask(q,adj).bit_count() if q else None)
if remaining.size:
    print("remaining four-clique projections:", remaining[:30].tolist())
```
