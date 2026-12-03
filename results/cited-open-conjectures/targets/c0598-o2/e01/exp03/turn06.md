```python
from itertools import combinations, permutations, product
from math import factorial, prod, perm
from collections import Counter
import numpy as np

# Count *all* P6 partitions with at most one contact per pair of triples.
# This gives an exact polynomial lower bound valid for EVERY completion
# of a single-contact mask, not just one witness for each positive mask.
pairs = list(combinations(range(6), 2))
pid = {p:i for i,p in enumerate(pairs)}
path = sum(1 << pid[i,i+1] for i in range(5))
nonpath = ((1<<15)-1) ^ path
cliques = []
incident = [[] for _ in pairs]
for size in range(2,7):
    for S in combinations(range(6),size):
        E = sum(1<<pid[p] for p in combinations(S,2))
        h = len(cliques)
        cliques.append((S,E))
        for p in combinations(S,2):
            incident[pid[p]].append(h)

positions = list(permutations(range(3)))
singlebits = [(i,j) for i in range(3) for j in range(i,3)]
lookup = np.array([[1<<singlebits.index(tuple(sorted((i,j)))) for j in range(3)]
                   for i in range(3)],dtype=np.uint8)
orders = np.array(list(product(positions,repeat=6)),dtype=np.uint8).transpose(1,2,0)
contacts = {(a,b,i,j):lookup[orders[a,i],orders[b,j]]
            for a,b in pairs for i in range(3) for j in range(3)}

hist = np.zeros((19,4096),dtype=np.int64)
templates = Counter()
def emit(chosen,usage):
    # Every shared label is identified by its membership set (no two
    # such labels can have the same set, by pairwise linearity).
    # Singleton labels within a row may be permuted without changing
    # the equality partition.
    req = np.zeros(6**6,dtype=np.uint8)
    forbid = np.zeros_like(req)
    k = [0]*6
    for h in chosen:
        S,_ = cliques[h]
        for a,b in combinations(S,2):
            dest = forbid if b==a+1 else req
            dest |= contacts[a,b,k[a],k[b]]
        for a in S:
            k[a] += 1
    assert k==usage
    B = len(chosen)+18-sum(k)
    denom = prod(factorial(3-d) for d in k)
    H = np.bincount((req.astype(np.int32)<<6) | forbid,minlength=4096)
    assert np.all(H%denom==0)
    hist[B] += H//denom
    templates[B] += 1

def visit(left,chosen,usage):
    if not left:
        emit(chosen,usage)
        return
    pivot = (left&-left).bit_length()-1
    for h in incident[pivot]:
        S,E = cliques[h]
        if E & ~left or any(usage[a]==3 for a in S):
            continue
        for a in S:
            usage[a] += 1
        visit(left^E,chosen+[h],usage)
        for a in S:
            usage[a] -= 1

for extra in range(32):
    graph = nonpath | sum(1<<pid[i,i+1] for i in range(5) if extra>>i&1)
    visit(graph,[],[0]*6)

def conjugate(m,p):
    return sum(int(lookup[p[i],p[j]]) for b,(i,j) in enumerate(singlebits) if m>>b&1)
orb = {}
for m in range(64):
    orb.setdefault(min(conjugate(m,p) for p in positions),[]).append(m)
print("unordered shared-label templates by number of label blocks:",sorted(templates.items()))
out = {}
for m in range(64):
    good = [i for i in range(4096) if not ((i>>6)&~m or (i&63)&m)]
    coeff = hist[:,good].sum(axis=1)
    out[m] = {b:int(x) for b,x in enumerate(coeff) if x}
for m,ms in sorted(orb.items()):
    assert all(out[z]==out[m] for z in ms)
    if out[m]:
        print(f"omitted={m:02x} orbit={len(ms)} linear I6 coefficients:",out[m],
              "value(24):",sum(a*perm(24,b) for b,a in out[m].items()))
print("masks with positive universal lower bound:",sum(bool(p) for p in out.values()))
```
