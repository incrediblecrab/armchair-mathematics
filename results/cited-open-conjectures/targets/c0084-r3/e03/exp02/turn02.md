```python
import numpy as np
from collections import Counter, defaultdict
from itertools import combinations
from string import ascii_uppercase

# Encode g by g^{-1} rho in simple-coroot pairings; rho has all pairings 1.
A = ((2,-1,0,0), (-1,2,-1,0), (0,-2,2,-1), (0,0,-1,2))
orbit = [(1,1,1,1)]
index = {orbit[0]: 0}
word, parent, last, right = [""], [0], [0], []
for u, v in enumerate(orbit):
    row = []
    for i in range(4):
        h = tuple(v[j] - v[i]*A[j][i] for j in range(4))
        if h not in index:
            index[h] = len(orbit)
            orbit.append(h)
            word.append(word[u] + str(i+1))
            parent.append(u)
            last.append(i)
        row.append(index[h])
    right.append(row)

n = len(word)
R = np.array(right, dtype=np.int16)
L = np.array(list(map(len, word)), dtype=np.int16)
P = np.empty((n,n), dtype=np.int16)
P[:,0] = np.arange(n)
dual = [0]  # diagram involution 1 <-> 4, 2 <-> 3
for u in range(1,n):
    P[:,u] = R[P[:,parent[u]],last[u]]
    dual.append(int(R[dual[parent[u]],3-last[u]]))
inv = (P == 0).argmax(axis=1)
T = np.unique(P[R,inv[:,None]])
N = P[T].T
assert (n,len(T)) == (1152,24)
D = (L[R] < L[:,None]) @ np.array([1,2,4,8])

# Independent ideal construction: take the union of ideals of all lower covers.
I = np.eye(n, dtype=bool)
for u in range(n):
    for y in N[u,L[N[u]] == L[u]-1]:
        I[u] |= I[y]
deg = sum((I[:,P[t]].astype(np.int16) for t in T))
assert np.all(deg.diagonal() == L) and np.all((deg-L[:,None])[I] >= 0)

groups = set()
for a,b in combinations(T,2):
    r = P[a,b]
    s = P[r,r]
    if s and P[s,s] == 0:
        rot = [0,r,s,P[r,s]]
        groups.add(tuple(sorted(rot + list(P[rot,a]))))

blocked = defaultdict(list)
for H in sorted(groups):
    h = np.array(H)
    ht = np.intersect1d(h,T)
    hlabels = tuple(map(int,np.searchsorted(T,ht)))
    for base in np.flatnonzero(P[h].min(axis=0) == np.arange(n)):
        v = P[h,base]
        ranks = (L[P[ht[:,None],v]] < L[v]).sum(axis=0)
        seven = np.flatnonzero(I[:,v].sum(axis=1) == 7)
        for x in v[ranks == 1]:
            ys = v[ranks == 2]
            f = tuple(map(int,np.flatnonzero(np.isin(N[x],ys))))
            assert len(f) == 2
            for w in seven[deg[seven,x] == L[seven]]:
                C = D[w] & D[x]
                if not ((D[ys] & C) == C).any():
                    blocked[int(w),int(x)].append((hlabels,f))
assert (len(blocked),sum(map(len,blocked.values()))) == (52,56)

def desc(m):
    return "".join(str(i+1) for i in range(4) if (m>>i)&1) or "-"
def labels(ks):
    return "".join(ascii_uppercase[k] for k in ks)
def upward(w,x):
    return np.flatnonzero(I[w,N[x]] & (L[N[x]] > L[x]))
def positive(w,x):
    ks = upward(w,x)
    return ks[deg[w,N[x,ks]] > L[w]]
def kept(w,x,ks):
    C = D[w] & D[x]
    return ks[(D[N[x,ks]] & C) == C]

print("Reflection key (a letter means the literal image tx for that t):")
print(" ".join(f"{ascii_uppercase[k]}={word[t]}" for k,t in enumerate(T)))
print("All doubly blocked slices, modulo diagram involution (replace each digit i by 5-i).")
print("Other positive labels grouped as labels:D_R(tx):degree; * means retains C.")
bytop, coverhist = Counter(), Counter()
for (w,x), slices in sorted(blocked.items()):
    C = D[w] & D[x]
    pos = positive(w,x)
    ok = kept(w,x,pos)
    bytop[L[w],desc(C)] += 1
    coverhist[len(ok),int((L[N[x,ok]] == L[x]+1).sum())] += 1
    assert (dual[w],dual[x]) in blocked
    if (w,x) > (dual[w],dual[x]):
        continue
    for h,f in slices:
        assert set(f) <= set(pos)
        parts = defaultdict(list)
        for k in sorted(set(pos)-set(f)):
            y = N[x,k]
            parts[int(D[y]),int(deg[w,y])].append(k)
        listing = " ".join(f"{labels(ks)}:{desc(m)}:{d}{'*' if (m&C)==C else ''}"
                           for (m,d),ks in sorted(parts.items()))
        print(f"w={word[w]} x={word[x]} C={desc(C)} H={labels(h)} forced={labels(f)} | {listing}")
print("Endpoint counts by (top length,C):",sorted(bytop.items()))
print("Endpoint counts by (positive maximal neighbors, covers among them):",sorted(coverhist.items()))

w,x = min(blocked, key=lambda p: (len(kept(*p,positive(*p))),L[p[0]],L[p[1]],word[p[0]],word[p[1]]))
print("Fewest-survivor example: w,x,lengths,degree(x),D_R(w),D_R(x) =",
      word[w],word[x],int(L[w]),int(L[x]),int(deg[w,x]),desc(D[w]),desc(D[x]))
print("H and forced reflection labels:",[(labels(h),labels(f)) for h,f in blocked[w,x]])
print("All upward images <= w (label,t,tx,D_R(tx),degree):")
for k in upward(w,x):
    y = N[x,k]
    print(ascii_uppercase[k],word[T[k]],word[y],desc(D[y]),int(deg[w,y]))
```
