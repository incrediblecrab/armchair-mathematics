```python
from collections import Counter
from itertools import combinations
from math import gcd
from random import Random
import numpy as np

# Tail rows and normalized values both have labels 2,...,22.
L = range(2, 23)
edges = list(combinations(L, 2))
Z = 300

# Each signature is a linear form in W, represented exactly by its coefficients.
forms = [Counter()]
for s in range(3, 23):
    for a in range(3, 23):
        forms.append(Counter({(2,a):1, (s,2):1, (s,a):-1, (2,2):-1}))

def matchings(f, g):
    d = f.copy()
    d.subtract(g)
    assert all(abs(v) <= 1 for v in d.values())
    pos = sorted(k for k,v in d.items() if v == 1)
    neg = sorted(k for k,v in d.items() if v == -1)
    for i in (0, 1):
        p = sorted(k[i] for k in pos)
        assert p == sorted(k[i] for k in neg) and len(set(p)) == len(p)
    assert len(pos) in (2, 3)
    return pos, neg

types = Counter(len(matchings(f,g)[0]) for f,g in combinations(forms,2))
print("symbolic signatures, available ranks, pair types:", len(forms), Z, sorted(types.items()))

# Also build a numerical table deliberately satisfying the increasing-message filter.
def normalized_swap(i,j):
    m = list(range(23))
    m[i],m[j] = m[j],m[i]
    h = pow(m[1]-m[0], -1, 23)
    return tuple((h*(x-m[0])) % 23 for x in m[2:])

ball = [tuple(L)] + [normalized_swap(i,j) for i,j in combinations(range(23),2)]
anchors = ball[1:44]
def inverse(p):
    return tuple(2+p.index(x) for x in L)
assert len(set(ball)) == 254 and set(map(inverse,anchors)) == set(anchors)
fixed = [p for p in anchors if p == inverse(p)]
reps = [p for p in anchors if p < inverse(p)]
print("anchor involutions, inverse pairs:", len(fixed), len(reps))

# Changing W[i,j] by v and W[j,i] by -v preserves all 210 tail-swap ranks.
A = np.array([[int(p[i-2] == j)-int(p[j-2] == i) for i,j in edges] for p in reps])
def right_inverse(q):
    k,n = A.shape
    B = np.hstack((A % q, np.eye(k,dtype=int)))
    piv = []
    for r in range(k):
        j = next((j for j in range(n) if gcd(int(B[r,j]),q) == 1), None)
        if j is None:
            return None
        B[r] = B[r]*pow(int(B[r,j]),-1,q) % q
        v = B[:,j].copy()
        v[r] = 0
        B = (B - v[:,None]*B[r]) % q
        piv.append(j)
    H = np.zeros((n,k),dtype=int)
    H[piv] = B[:,n:]
    assert np.array_equal(A@H % q, np.eye(k,dtype=int))
    return H

H = right_inverse(Z)
if H is None:
    parts = [(q,right_inverse(q)) for q in (4,3,25)]
    if all(h is not None for q,h in parts):
        H = sum((Z//q)*pow(Z//q,-1,q)*h for q,h in parts) % Z
if H is None:
    print("No full right inverse found; symbolic obstruction above is independent of this search.")
else:
    def rank(p):
        return sum(int(W[i,x]) for i,x in zip(L,p)) % Z

    for seed in range(20000):
        W = np.zeros((23,23),dtype=int)
        ds = Random(seed).sample(range(1,Z),len(edges))
        for (i,j),v in zip(edges,ds):
            W[j,i] = v
        used = {0,*ds,*(rank(p) for p in fixed)}
        if len(used) != 211+len(fixed):
            continue
        free = set(range(Z))-used
        todo = {k:(rank(p)+rank(inverse(p)))%Z for k,p in enumerate(reps)}
        targets = [None]*len(reps)
        while todo:
            options = {k:[x for x in sorted(free) if x < (v-x)%Z and (v-x)%Z in free]
                       for k,v in todo.items()}
            k = min(todo,key=lambda k:len(options[k]))
            if not options[k]:
                break
            x = targets[k] = options[k][0]
            free.difference_update((x,(todo.pop(k)-x)%Z))
        if todo:
            continue
        delta = H @ (np.array(targets)-np.array([rank(p) for p in reps])) % Z
        for (i,j),v in zip(edges,delta):
            W[i,j] = (W[i,j]+v)%Z
            W[j,i] = (W[j,i]-v)%Z
        nball = len(set(map(rank,ball)))
        assert nball == 254
        print("passing table seed, distinct increasing-ball ranks:", seed,nball)
        print("nonzero upper-triangle corrections (i,j,v):",
              [(i,j,int(v)) for (i,j),v in zip(edges,delta) if v])
        break
    else:
        raise RuntimeError("no table passed the local filter in the specified search")

    def value(f):
        return sum(int(W[i,j])*v for (i,j),v in f.items()) % Z
    vals = list(map(value,forms))
    counts = Counter(vals)
    print("distinct signature residues, equal pairs:",
          len(counts),sum(c*(c-1)//2 for c in counts.values()))
    i,j = next((i,j) for i,j in combinations(range(len(forms)),2) if vals[i]==vals[j])
    U,V = matchings(forms[i],forms[j])
    def complete(partial):
        d = dict(partial)
        d.update(zip(sorted(set(L)-set(d)),sorted(set(L)-set(d.values()))))
        return (0,1)+tuple(d[k] for k in L)
    m,m1 = complete(U),complete(V)
    r = rank(m[2:])
    assert r == rank(m1[2:])
    slots = list(combinations(range(25),2))[r]
    def center(m):
        it = iter(m)
        w = [23+slots.index(i) if i in slots else next(it) for i in range(25)]
        if sum(x>y for x,y in combinations(w,2)) % 2:
            a,b = slots
            w[a],w[b] = w[b],w[a]
        return w
    e,f = center(m),center(m1)
    # Right actions: f = p e means f[i] = e[p[i]].
    p = [e.index(x) for x in f]
    cycles = []
    seen = set()
    for x in range(25):
        if x not in seen:
            cyc = []
            while x not in seen:
                seen.add(x)
                cyc.append(x)
                x = p[x]
            if len(cyc)>1:
                cycles.append(cyc)
    assert sorted(map(len,cycles)) in ([3],[2,2])
    print("equal signature indices and residue:",i,j,vals[i])
    print("normalized messages:",m,m1)
    print("common rank, zero-based marker slots, cycles of f e^-1:",r,slots,cycles)
```
