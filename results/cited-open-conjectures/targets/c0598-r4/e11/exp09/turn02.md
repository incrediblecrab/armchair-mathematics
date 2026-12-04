```python
from itertools import combinations, product
from collections import Counter
import numpy as np

def norm(v):
    a = next(z for z in v if z)
    return tuple(a*z % 3 for z in v)

V = [v for v in product(range(3), repeat=4) if any(v) and norm(v) == v]
idx = {v:i for i,v in enumerate(V)}
def sp(a,b):
    return (a[0]*b[1] - a[1]*b[0] + a[2]*b[3] - a[3]*b[2]) % 3
def span(a,b):
    return tuple(sorted((idx[a], idx[b], *(
        idx[norm(tuple((u+s*v)%3 for u,v in zip(a,b)))] for s in (1,-1)))))

L = sorted({span(a,b) for a,b in combinations(V,2) if sp(a,b)})
edge = {}
dual = []
for k,l in enumerate(L):
    for i,j in combinations(range(4),2):
        edge[l[i],l[j]] = edge[l[j],l[i]] = (k,(i^j)-1)
    dual.append(L.index(tuple(i for i,p in enumerate(V) if all(sp(p,V[v]) == 0 for v in l))))
x = 0
star = [k for k,l in enumerate(L) if x in l]
disjoint_pairs = [(k,j) for k,j in enumerate(dual) if k<j and x not in L[k]+L[j]]
assert (len(V),len(L),len(star),len(disjoint_pairs)) == (40,90,9,36)
for k,j in disjoint_pairs:
    assert not set(L[k]) & set(L[j])
    assert all((u,v) not in edge for u in L[k] for v in L[j])

# E and F denote known edges and known nonedges, respectively.
# A six-tuple is emitted only after all 15 pair statuses are known.
def paths(E,F):
    def extend(p,avail):
        u = p[-1]
        if len(p) == 6:
            if p[0] < u:
                yield p
            return
        cand = avail & E[u]
        while cand:
            b = cand & -cand
            cand ^= b
            yield from extend(p+(b.bit_length()-1,),avail & F[u])
    for u in range(len(E)):
        yield from extend((u,), (1<<len(E))-1)

# Exact table on two perpendicular lines plus x. For each pair of
# neighborhood masks at x, retain just the digit pairs allowing no P6.
table = np.zeros((16,16),dtype=np.int16)
for a,b,d,e in product(range(16),range(16),range(3),range(3)):
    E = [0]*9
    def add(i,j):
        E[i] |= 1<<j
        E[j] |= 1<<i
    for start,h,f in ((0,a,d),(4,b,e)):
        for i,j in combinations(range(4),2):
            if (i^j)-1 != f:
                add(start+i,start+j)
        for i in range(4):
            if h>>i & 1:
                add(8,start+i)
    F = [511 ^ (1<<i) ^ m for i,m in enumerate(E)]
    if next(paths(E,F),None) is None:
        table[a,b] |= 1<<(3*d+e)

A = np.array(list(product(range(3),repeat=9)),dtype=np.uint8)
hit = np.zeros((len(A),40),dtype=np.uint8)
for t,k in enumerate(star):
    for v in L[k]:
        if v != x:
            hit[:,v] = A[:,t] != edge[x,v][1]
def hitmask(k):
    return sum(hit[:,u] << i for i,u in enumerate(L[k]))
allowed = [table[hitmask(k),hitmask(j)] for k,j in disjoint_pairs]
fails = sum((h==0).astype(np.int16) for h in allowed)
good = list(map(int,np.flatnonzero(fails==0)))
print("star assignments by number of impossible nine-vertex restrictions:",
      sorted(Counter(map(int,fails)).items()),flush=True)
print("remaining branches:",len(good),flush=True)

coverage = {}
fixed_counts, path_counts = Counter(), Counter()
for t,s in enumerate(good):
    dom = [7]*90
    for pos,k in enumerate(star):
        dom[k] = 1<<int(A[s,pos])
    for (k,j),h in zip(disjoint_pairs,allowed):
        m = int(h[s])
        dom[k] &= sum(1<<d for d in range(3) if m & (7<<(3*d)))
        dom[j] &= sum(1<<e for e in range(3) if m & (73<<e))
    assert all(dom)
    fixed_counts[sum(d.bit_count()==1 for d in dom)] += 1
    E,F = [0]*40,[0]*40
    for u,v in combinations(range(40),2):
        if (u,v) not in edge:
            B = F
        else:
            k,d = edge[u,v]
            if not (dom[k] & (1<<d)):
                B = E
            elif dom[k] == 1<<d:
                B = F
            else:
                continue
        B[u] |= 1<<v
        B[v] |= 1<<u
    n = 0
    for p in paths(E,F):
        assert all(((E if j==i+1 else F)[p[i]] >> p[j]) & 1
                   for i,j in combinations(range(6),2))
        coverage[p] = coverage.get(p,0) | (1<<t)
        n += 1
    path_counts[n] += 1
    if n == 0:
        print("branch without forced path:",''.join(map(str,A[s])),flush=True)

print("branches by number of singleton line domains:",sorted(fixed_counts.items()))
print("branches by exact number of fully forced P6s:",sorted(path_counts.items()))
print("star line IDs:",star)
print("eligible stars in branch order:",[''.join(map(str,A[s])) for s in good])
left = (1<<len(good))-1
while left and coverage:
    p = min(coverage,key=lambda q:(-(coverage[q]&left).bit_count(),q))
    m = coverage[p] & left
    if not m:
        break
    print("forced ordered P6, newly covered branches (zero-based bitmask):",p,hex(m))
    left ^= m
print("unexcluded branches:",left.bit_count(),hex(left))
```
