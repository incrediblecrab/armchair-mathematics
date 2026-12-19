```python
from itertools import combinations
import numpy as np

def full_group_check(n):
    # Independent check: no triple degree formula or componentwise Bruhat test.
    # BFS gives Coxeter lengths and reduced words; subwords give full ideals.
    e = tuple(range(1,n+1))
    W, ix, length, parent, last, right = [e], {e:0}, [0], [-1], [-1], []
    for k,p in enumerate(W):
        row = []
        for s in range(n):
            v = list(p)
            if s+1 == n:
                v[s] = -v[s]
            else:
                v[s],v[s+1] = v[s+1],v[s]
            v = tuple(v)
            if v not in ix:
                ix[v] = len(W)
                W.append(v); length.append(length[k]+1)
                parent.append(k); last.append(s)
            row.append(ix[v])
        right.append(row)
    length = np.array(length)
    right = np.array(right,dtype=np.int32)
    J = [s for s in range(n) if s!=2]
    ismax = np.all(length[right[:,J]] < length[:,None],axis=1)
    M = np.flatnonzero(ismax)
    def triple(p):
        return tuple(sorted(p[:3], key=lambda v: v if v>0 else 2*n+1+v))
    bytriple = {triple(W[z]):z for z in M}
    project = np.array([bytriple[triple(p)] for p in W])
    def ideal(z):
        word = []
        while z:
            word.append(last[z])
            z = parent[z]
        I = np.zeros(len(W),dtype=bool)
        I[0] = True
        for s in reversed(word):
            I |= I[right[:,s]]
        return I
    ideals = np.stack([ideal(z) for z in M])
    le = ideals[:,M].T
    # T acts on the LEFT, by a sign flip or a signed interchange of values.
    labels = [(a,0) for a in e]+[(a,s*b) for a,b in combinations(e,2) for s in (1,-1)]
    left = np.empty((len(W),len(labels)),dtype=np.int32)
    for k,(a,b) in enumerate(labels):
        f = {v:v for i in e for v in (i,-i)}
        if b:
            f[a],f[b],f[-a],f[-b] = b,a,-b,-a
        else:
            f[a],f[-a] = -a,a
        left[:,k] = [ix[tuple(map(f.__getitem__,p))] for p in W]

    intervals = relevant = unique = failures = 0
    for j,w in enumerate(M):
        I = ideals[j]
        assert np.array_equal(I,I[project])
        d = I[left].sum(axis=1)
        assert np.array_equal(d[I],d[project[I]]) and d[w]==length[w]
        positive = I[M] & (d[M]>length[w])
        need = I[M] & (d[M]==length[w]) & le[:,positive].any(axis=1)
        intervals += int(I[M].sum())
        relevant += int(need.sum())
        for x in M[need]:
            y = left[x]
            keep = I[y] & ismax[y] & (length[y]>length[x])
            k = int((d[y[keep]]>length[w]).sum())
            unique += k==1
            failures += k==0
            if n==5 and triple(W[w])==(-4,-2,-1) and triple(W[x])==(1,2,-3):
                print("full seed x,w,length(w),d(x),d(w):",
                      W[x],W[w],int(length[w]),int(d[x]),int(d[w]))
                print("all upward maximal neighbors (left label, window, full degree):",
                      [(labels[t],W[y[t]],int(d[y[t]])) for t in np.flatnonzero(keep)])
                z = y[labels.index((2,5))]
                print("hidden reflection (2,5):",W[z],"maximal?",bool(ismax[z]),
                      "in interval?",bool(I[z] and length[z]>length[x]),
                      "d:",int(d[z]),"coset maximum:",W[project[z]])
    print("full-group n,|W|,|M|,intervals,need,unique,failures:",
          n,len(W),len(M),intervals,relevant,unique,failures,flush=True)

for n in (4,5,6):
    full_group_check(n)
print("totals for the exhaustive triple runs, n=3..19: intervals and zero-bottom intervals needing detection:",
      sum([35,444,2464,9144,26579,65464,142968,284928,528363,924308,1540968,2467192,
           3816267,5730032,8383312,11988672,16801491]),
      sum([0,4,12,26,48,80,124,182,256,348,460,594,752,936,1148,1390,1664]))
```
