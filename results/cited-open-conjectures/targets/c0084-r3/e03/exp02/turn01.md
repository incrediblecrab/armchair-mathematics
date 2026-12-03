```python
import numpy as np
from itertools import combinations
from collections import Counter, defaultdict

# Words multiply left to right. Simple reflections act on columns of
# simple-root coordinates by subtracting row i of A from coordinate i.
A = np.array([[2,-1,0,0],[-1,2,-1,0],[0,-2,2,-1],[0,0,-1,2]], dtype=np.int16)
E = np.eye(4, dtype=np.int16)
S = [E.copy() for _ in range(4)]
for i in range(4):
    S[i][i] -= A[i]

mat, word, parent, last = [E], [""], [0], [0]
index, edges = {E.tobytes(): 0}, []
for u, g in enumerate(mat):
    row = []
    for i, s in enumerate(S):
        h = g @ s
        key = h.tobytes()
        if key not in index:
            index[key] = len(mat)
            mat.append(h)
            word.append(word[u] + str(i+1))
            parent.append(u)
            last.append(i)
        row.append(index[key])
    edges.append(row)

n = len(mat)
assert n == 1152
R = np.array(edges, dtype=np.int16)
L = np.array(list(map(len, word)), dtype=np.int16)
P = np.empty((n,n), dtype=np.int16)  # P[a,b] = ab
P[:,0] = np.arange(n)
I = np.zeros((n,n), dtype=bool)     # I[w,x] iff x <= w
I[0,0] = True
for u in range(1,n):
    p, i = parent[u], last[u]
    P[:,u] = R[P[:,p], i]
    I[u] = I[p] | I[p, R[:,i]]
inv = (P == 0).argmax(axis=1)
assert np.all(P[inv,np.arange(n)] == 0)
T = np.unique(P[R,inv[:,None]])      # (g s_i) g^{-1}
assert len(T) == 24 and L.max() == 24
N = P[T].T                          # N[x,k] = T[k] x
D = ((L[R] < L[:,None]) @ np.array([1,2,4,8], dtype=np.int16))
degree = np.zeros((n,n), dtype=np.int16)
for t in T:
    degree += I[:,P[t]]
Q = degree - L[:,None]
assert np.all(Q[I] >= 0) and np.all(Q.diagonal() == 0)
assert np.array_equal((L[N] < L[:,None]).sum(axis=1), L)
assert np.all(I[N,np.arange(n)[:,None]] == (L[N] > L[:,None]))

def subgroup(a,b):
    rot = P[a,b]
    powers = [0,rot,P[rot,rot],P[P[rot,rot],rot]]
    return tuple(sorted(powers + [P[r,a] for r in powers]))

groups = set()
order4 = 0
for a,b in combinations(T,2):
    r = P[a,b]
    rr = P[r,r]
    if rr != 0 and P[rr,rr] == 0:
        order4 += 1
        groups.add(subgroup(a,b))
std = subgroup(R[0,1],R[0,2])
assert std in groups
print("elements, reflections, order-four unordered pairs, distinct subgroups:",
      n,len(T),order4,len(groups))

counts = defaultdict(Counter)
pairs = defaultdict(set)
forced_hist = defaultdict(Counter)
bottom_q = defaultdict(Counter)
stalled = {}
examples = {}

def save(label, case):
    H,v,ranks,w,x,forced = case
    key = (L[w],L[x],word[w],word[x],H)
    if label not in examples or key < examples[label][0]:
        examples[label] = (key,case)

def desc(mask):
    return "".join(str(i+1) for i in range(4) if (int(mask)>>i)&1) or "-"

def wd(u):
    return word[u] or "e"

for H in sorted(groups):
    kind = "standard" if H == std else "nonstandard"
    hh = np.array(H)
    ht = np.intersect1d(hh,T)
    assert len(ht) == 4 and len(H) == 8
    seen = np.zeros(n, dtype=bool)
    for base in range(n):
        if seen[base]:
            continue
        v = P[hh,base]
        assert not seen[v].any()
        seen[v] = True
        counts[kind]["cosets"] += 1
        ranks = (L[P[ht[:,None],v]] < L[v]).sum(axis=0)
        assert sorted(ranks) == [0,1,1,2,2,3,3,4]
        forced = v[ranks == 2]
        seven = np.flatnonzero(I[:,v].sum(axis=1) == 7)
        assert not I[seven, v[ranks == 4][0]].any()
        counts[kind]["seven_slices"] += len(seven)
        for x in v[ranks == 1]:
            assert np.isin(forced,N[x]).all() and I[forced,x].all()
            bottom_q[kind].update(map(int,Q[seven,x]))
            for w in seven[Q[seven,x] == 0]:
                C = D[x] & D[w]
                assert np.all(Q[w,forced] > 0)
                k = int(((D[forced] & C) == C).sum())
                forced_hist[kind][k] += 1
                pair = (int(w),int(x))
                pairs[kind,"any"].add(pair)
                pairs[kind,k].add(pair)
                case = (H,v,ranks,w,x,forced)
                save((kind,k),case)
                if k == 0:
                    pos = N[x][(L[N[x]] > L[x]) & I[w,N[x]] & (Q[w,N[x]] > 0)]
                    other = pos[~np.isin(pos,forced)]
                    ok = other[(D[other] & C) == C]
                    stalled[pair] = (len(pos),len(ok))
                    if not len(ok):
                        save("COUNTEREXAMPLE",case)

for kind in ("standard","nonstandard"):
    print(kind,dict(counts[kind]),"rank-one bottom defect histogram",sorted(bottom_q[kind].items()))
    print("  eligible incidences by number of forced neighbors retaining C:",sorted(forced_hist[kind].items()))
    print("  distinct (w,x): total/by 0,1,2 surviving forced neighbors",
          [len(pairs[kind,k]) for k in ("any",0,1,2)])
print("distinct eligible endpoint pairs overall:",len(pairs["standard","any"] | pairs["nonstandard","any"]))
print("distinct endpoint pairs with a doubly blocked slice:",len(stalled))
print("for these, histogram (other positive upward images, other retaining C):",
      sorted(Counter((a-2,b) for a,b in stalled.values()).items()))
print("counterexample endpoint pairs:",sum(b == 0 for a,b in stalled.values()))

def detail(label,case):
    H,v,ranks,w,x,forced = case
    C = D[x] & D[w]
    print("\nEXAMPLE",label,"w,x =",wd(w),wd(x),"lengths =",int(L[w]),int(L[x]),
          "right descents =",desc(D[w]),desc(D[x]),"C =",desc(C),"d_w(x) =",int(degree[w,x]))
    print("H reflection words:",[wd(t) for t in H if t in T])
    print("coset (intrinsic rank, word, in ideal, full degree if inside):",
          sorted((int(j),wd(y),bool(I[w,y]),int(degree[w,y]) if I[w,y] else None)
                 for j,y in zip(ranks,v)))
    print("ALL upward images <= w (left reflection, image, D_R, degree, retains C, forced):",
          [(wd(t),wd(y),desc(D[y]),int(degree[w,y]),bool((D[y]&C)==C),bool(y in forced))
           for t,y in zip(T,N[x]) if L[y] > L[x] and I[w,y]])

if "COUNTEREXAMPLE" in examples:
    detail("COUNTEREXAMPLE",examples["COUNTEREXAMPLE"][1])
else:
    for kind in ("nonstandard","standard"):
        for k in (0,1,2):
            if (kind,k) in examples:
                detail((kind,k),examples[kind,k][1])
                break
```
