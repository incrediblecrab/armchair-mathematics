```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

V = tuple(combinations(range(1,8),3))
ix = {v:i for i,v in enumerate(V)}
def mask(it):
    return sum(1 << i for i in it)
def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def image(x,p):
    return mask(p[i] for i in ids(x))

F = (1 << 35)-1
M = list(map(mask,V))
D = [mask(j for j in range(35) if not m & M[j]) for m in M]
a = ix[(1,2,3)]
S = list(ids(D[a]))
X = [i for i in range(35) if (M[a] & M[i]).bit_count() == 2]
Y = [i for i in range(35) if (M[a] & M[i]).bit_count() == 1]
assert (len(S),len(X),len(Y)) == (4,12,18)
def local(q,L):
    return mask(j for j,i in enumerate(L) if q >> i & 1)

# In the full singleton-shore switch, count all path supports before deletion.
E = [D[i] ^ ((F ^ (1<<a)) if i == a else (1<<a)) for i in range(35)]
paths = set()
def extend(i,q,avail,t):
    if t == 6:
        paths.add(q)
        return
    for j in ids(avail & E[i]):
        extend(j,q | (1<<j),avail & ~E[i] & ~(1<<j),t+1)
for i in range(35):
    extend(i,1<<i,F ^ (1<<i),1)
assert all(not q & (1<<a) for q in paths)
triples = [(local(q,S),local(q,X),local(q,Y)) for q in paths]
assert all((D[s] & ~((1<<a)|mask(X))) == 0 for s in S)
assert max((D[v] & mask(S)).bit_count() for v in X+Y) == 1
print("singleton-shore full-switch induced P6s:",len(paths),
      "through singleton:",sum(bool(q & (1<<a)) for q in paths),flush=True)

# The remaining permutations after fixing the singleton form S3 x S4.
group = []
for p in permutations((1,2,3)):
    for q in permutations((4,5,6,7)):
        f = (0,)+p+q
        h = [ix[tuple(sorted(f[t] for t in v))] for v in V]
        group.append(tuple(tuple(L.index(h[v]) for v in L) for L in (S,X,Y)))

weights = np.fromiter((i.bit_count() for i in range(1<<18)),np.int16)
sizes = Counter()
orbits = Counter()
xpats = Counter()
examples = {}
for d in (3,4):
    # With <=2 retained specials the singleton plus those specials dominates.
    sm = (1<<d)-1
    H = [(px,py) for ps,px,py in group if image(sm,ps)==sm]
    fixed_paths = [(x,y) for s,x,y in triples if s & ~sm == 0]
    attach = [local(D[s],X) for s in S[:d]]
    todo = {x for x in range(1<<12) if all(x & h for h in attach)}
    while todo:
        x = min(todo)
        orbit = {image(x,px) for px,py in H}
        todo.difference_update(orbit)
        xpats[d,"tried"] += 1
        # Connectivity is exactly attachment of every retained special:
        # every nonspecial retained vertex is adjacent to a.
        # Mark precisely the Y sets containing a P6 after fixing S and X.
        forbidden = {y0 for x0,y0 in fixed_paths if x0 & ~x == 0}
        if 0 in forbidden:
            continue
        bad = np.zeros(1<<18,dtype=bool)
        bad[list(forbidden)] = True
        for j in range(18):
            z = bad.reshape(-1,2,1<<j)
            z[:,1,:] |= z[:,0,:]
        base = 1+d+x.bit_count()
        sel = np.flatnonzero(~bad & (weights+base >= 23) & (weights+base <= 32))
        if not len(sel):
            continue
        xpats[d,"nonempty"] += 1
        def hist(v):
            return np.bincount(base+weights[v],minlength=36)
        h = hist(sel)
        K = [py for px,py in H if image(x,px)==x]
        assert len(orbit)*len(K) == len(H)
        # Burnside on Y under the stabilizer of the retained X set.
        fixed = np.zeros(36,dtype=np.int64)
        for py in K:
            ok = sel
            for j,k in enumerate(py):
                if j != k:
                    ok = ok[(((ok >> j) ^ (ok >> k)) & 1) == 0]
            fixed += hist(ok)
        assert not np.any(fixed % len(K))
        for n in np.flatnonzero(h):
            n = int(n)
            sizes[d,n] += int(h[n])*len(orbit)*(4 if d==3 else 1)
            orbits[d,n] += int(fixed[n])//len(K)
            if (d,n) not in examples:
                y = int(sel[np.flatnonzero(base+weights[sel]==n)[0]])
                live = (1<<a) | mask(S[:d]) | mask(X[j] for j in ids(x)) | mask(Y[j] for j in ids(y))
                examples[d,n] = ''.join('A' if i==a else 'B' if live>>i&1 else '-' for i in range(35))
                # Independent check of no dominating triple.
                assert all(live & ~(E[i]|E[j]|E[k]|mask((i,j,k)))
                           for i,j,k in combinations(ids(live),3))
print("X-pattern orbit counts:",sorted(xpats.items()))
print("d, order, singleton-fixed labeled completions, full label/shore-exchange orbits, example")
for d,n in sorted(sizes):
    print(d,n,sizes[d,n],orbits[d,n],examples[d,n])
print("total singleton-fixed completions:",sum(sizes.values()),"orbits:",sum(orbits.values()))
```
