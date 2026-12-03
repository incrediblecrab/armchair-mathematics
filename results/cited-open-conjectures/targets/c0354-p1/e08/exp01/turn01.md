```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from time import monotonic
import numpy as np

d = 9
def L(m, r):
    return sum(comb(m, i) for i in range(r + 1))

def products(p, q):
    return [2 * L(p + 2*r, r) * L(q + 2*(4-r), 4-r) for r in range(5)]

# Bit i represents middle label i+1. H[S,T] is the maximum prefix excess.
pref = np.array([[(S & ((1 << j)-1)).bit_count() for S in range(512)]
                 for j in range(10)], dtype=np.int16)
H = np.maximum.reduce([row[:, None] + row[None, :] - j
                       for j, row in enumerate(pref)])
V = [(a, S, b) for a in range(10) for b in range(10) for S in range(512)
     if H[S, S] >= max(2*a, 2*(S.bit_count()+b)-9)]
a, S, b = np.array(V, dtype=np.int16).T
k = pref[9, S] + b
C = H[S[:, None], S] >= np.maximum(a[:, None]+a, k[:, None]+k-9)
assert C.diagonal().all() and (C == C.T).all()
def bits(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")
N = [bits(row) for row in C]  # closed neighborhoods
def ids(mask):
    while mask:
        z = mask & -mask
        yield z.bit_length()-1
        mask ^= z

quart = [V.index((r, (1 << (2*r+e))-1, 4-r)) for r in range(5) for e in range(2)]
assert set(quart) == {i for i in range(len(V)) if a[i]+b[i] >= 4}
assert all(bool(C[u,v]) == (abs(i-j) <= 1)
           for i,u in enumerate(quart) for j,v in enumerate(quart))
# Verify containment for *every* common neighbor, not just the two quartics.
for i in range(9):
    u,v = quart[i:i+2]
    r, e = divmod(i, 2)
    s = 4-r
    j, h = (2*r, 2*r+1) if e == 0 else (2*r+2, 2*r+1)
    inside = (a+j-pref[j,S] <= r+e) & (k-pref[h,S] <= s)
    assert (~(C[u] & C[v]) | inside).all()
print("vertices, edges, quartic induced edges:", len(V), (int(C.sum())-len(V))//2, 9)
lo = [i for i in range(len(V)) if i not in quart]
mult = Counter((int(a[i]),int(b[i])) for i in lo)
print("lower multiplicities (a,b,count):", [(x,y,mult[x,y]) for x,y in sorted(mult)])

def U(q):
    return sum(c*comb(q,x)*comb(q,y) for (x,y),c in mult.items())
def differences(f, t, deg):
    row = [f(t+j) for j in range(deg+1)]
    out = []
    while row:
        out.append(row[0])
        row = [v-u for u,v in zip(row,row[1:])]
    return out
gap = lambda q: L(q+8,4)-U(q)
cut = 1
while min(differences(gap, cut, 4)) < 0:
    cut += 1
qs = [q for q in range(1,cut) if gap(q)<0]
print("U Newton coefficients at 0:", differences(U,0,3))
print("tail starts, gap Newton coefficients there:", cut, differences(gap,cut,4))
print("undiscarded q: count, min, max:", len(qs), min(qs), max(qs))

basis = sorted(set((x,y) for x,_,y in V))
tindex = [basis.index((x,y)) for x,_,y in V]
pvec = np.concatenate([np.arange(1,q+1,dtype=np.int64) for q in qs])
qvec = np.repeat(np.array(qs,dtype=np.int64),qs)
assert sum(comb(cut,x)*comb(cut,y) for x,_,y in V) < 2**63
assert max(products(cut,cut)) < 2**63
choose = np.array([[comb(t,j) for t in range(cut+1)] for j in range(5)],dtype=np.int64)
balls = np.array([[L(t+2*j,j) for t in range(cut+1)] for j in range(5)],dtype=np.int64)
B = np.maximum.reduce([2*balls[r,pvec]*balls[4-r,qvec] for r in range(5)])
W = np.array([choose[x,pvec]*choose[y,qvec] for x,y in basis])
degree = [n.bit_count() for n in N]
todo = {}
roots = {}
# Each color is a set of pairwise incompatible vertices. Sum of the largest
# weight in each color is an integer upper bound, not a clique estimate.
for label,forced in enumerate([None]+quart):
    vs = [v for v in lo if forced is None or C[forced,v]]
    roots[label] = vs
    extra = 0 if forced is None else W[tindex[forced]]
    counts = np.bincount([tindex[v] for v in vs],minlength=len(basis))
    active = np.flatnonzero(counts @ W + extra > B)
    raw = len(active)
    for pp,qq in [(0,0),(2,2),(2,3),(2,8),(5,8),(5,20),(16,16),(16,64)]:
        if not len(active):
            break
        w = [comb(pp,x)*comb(qq,y) for x,y in basis]
        order = sorted(vs, key=lambda v:(-w[tindex[v]],-degree[v],v))
        blocked, signatures = [], []
        for v in order:
            bit = 1 << v
            for j,mask in enumerate(blocked):
                if not mask & bit:
                    blocked[j] |= N[v]
                    signatures[j] |= 1 << tindex[v]
                    break
            else:
                blocked.append(N[v])
                signatures.append(1 << tindex[v])
        upper = np.zeros(len(active),dtype=np.int64)
        if forced is not None:
            upper += extra[active]
        for sig,multiplicity in Counter(signatures).items():
            upper += multiplicity*np.maximum.reduce([W[t,active] for t in ids(sig)])
        active = active[upper > B[active]]
    todo[label] = {(int(pvec[i]),int(qvec[i])) for i in active}
    print("branch, lower neighbors, raw survivors, color survivors:",
          label,len(vs),raw,len(active),flush=True)

remaining = set.union(*todo.values())
print("remaining parameter pairs:",len(remaining),
      "p,q maxima:",tuple(map(max,zip(*remaining))) if remaining else None)
if len(remaining)<=100:
    print("remaining:",sorted(remaining))

def audit(p,q,vs):
    tr = [V[v] for v in vs]
    for (x,m,y),(xx,mm,yy) in combinations_with_replacement(tr,2):
        assert max((m & ((1<<j)-1)).bit_count()+(mm & ((1<<j)-1)).bit_count()-j
                   for j in range(10)) >= max(x+xx,m.bit_count()+mm.bit_count()+y+yy-9)
        assert max(0,p-x-xx)+(m&mm).bit_count()+max(0,y+yy-q) >= p
        assert max(0,x+xx-p)+9-(m|mm).bit_count()+max(0,q-y-yy) >= q
    total = sum(comb(p,x)*comb(q,y) for x,m,y in tr)
    assert total > max(products(p,q))
    print("STRICT WIN n,p,q,count,products,traces:",p+q+9,p,q,total,products(p,q),tr,flush=True)

# Exact threshold search. Once a collection of color classes of total
# cost <= budget has been removed, any strict win hits the remaining set.
def search(p,q,label,deadline):
    forced = ([None]+quart)[label]
    weight = [comb(p,x)*comb(q,y) for x,_,y in V]
    order = sorted((v for v in roots[label] if weight[v]),
                   key=lambda v:(-weight[v],-degree[v],v))
    cn = [bits(C[v,order]) for v in order]
    wt = [weight[v] for v in order]
    nodes = 0
    def visit(P,budget):
        nonlocal nodes
        nodes += 1
        if nodes % 32 == 1 and monotonic()>deadline:
            raise TimeoutError
        if budget < 0:
            return []
        pool = P
        while pool:
            z = pool & -pool
            budget_cost = wt[z.bit_length()-1]
            if budget_cost > budget_left[0]:
                break
            budget_left[0] -= budget_cost
            avail = pool
            while avail:
                z = avail & -avail
                i = z.bit_length()-1
                pool ^= z
                avail &= ~cn[i]
        while pool:
            z = pool & -pool
            i = z.bit_length()-1
            pool ^= z
            P ^= z
            budget_left[0] = budget-wt[i]
            sol = visit(P & cn[i],budget-wt[i])
            if sol is not None:
                return [order[i]]+sol
        return None
    target = max(products(p,q))-(weight[forced] if forced is not None else 0)
    budget_left = [target]
    try:
        witness = visit((1<<len(order))-1,target)
    except TimeoutError:
        return "unresolved",nodes
    if witness is not None:
        audit(p,q,witness+([] if forced is None else [forced]))
        return "WIN",nodes
    return "excluded",nodes

# Start on the two proposed transition lines; keep a hard time budget for
# this first batch and distinguish interrupted searches from exclusions.
for p,q in [(2,8),(2,3),(4,16),(4,6)]:
    result = []
    for label in todo:
        if (p,q) in todo[label]:
            status,nodes = search(p,q,label,monotonic()+1.5)
            result.append((label,status,nodes))
    print("target p,q, five products, exact search on unpruned branches:",
          p,q,products(p,q),result,flush=True)
```
