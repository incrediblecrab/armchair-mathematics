```python
from itertools import combinations, permutations
from functools import reduce
from operator import xor
from collections import Counter
from random import Random

def model(circuit):
    z = max(circuit)
    it = iter((1,2,4,8,16))
    U = [0 if i == z else next(it) for i in range(6)]
    U[z] = reduce(xor, (U[i] for i in circuit if i != z))
    words = []
    types = [[0]*5 for _ in range(6)]
    acode = {0:0, 1:1, 2:2, 4:3, 5:4}
    for miss in range(1,6):
        for w in permutations(i for i in range(6) if i != miss):
            asc = sum(1 << i for i in range(4) if w[i] < w[i+1])
            if asc not in acode:
                continue
            S = [0]
            entry = [-1]*32
            for i in w:
                if U[i] in S:
                    break
                new = [t ^ U[i] for t in S]
                for t in new:
                    entry[t] = i
                S += new
            if len(S) != 32 or any(entry[t] > j for j,t in enumerate(U)):
                continue
            types[miss][acode[asc]] |= 1 << len(words)
            words.append(entry)
    allw = (1 << len(words))-1
    actions = {}
    for h in range(1,6):
        for v in range(1,32):
            if v in U:
                continue
            m = sum(1 << k for k,e in enumerate(words) if e[v] < h)
            if m != allw:
                actions.setdefault(m,(h,v))
    return U,[tuple(t) for t in types if any(t)],allw,list(actions.items())

def metrics(T,types):
    sa=sp=sr=sc=sb=pa=aa=bb=0
    for m in types:
        a,p,q,r,c = ((T & x).bit_count() for x in m)
        b = p+q+r
        sa+=a; sp+=p; sr+=r; sc+=c; sb+=b
        pa+=p*r; aa+=a*c; bb+=b*b
    return sp*sr-pa, sa*sc-aa, sb*sb-bb

def reconstruct(U,ids,acts):
    ext = sorted(acts[i][1] for i in ids)
    assert len({v for _,v in ext}) == len(ext)
    return [v for j,u in enumerate(U) for v in
            [*(v for h,v in ext if h == j),u]]

def assess(M,ids):
    U,types,allw,acts = M
    T = reduce(lambda t,i:t & acts[i][0],ids,allw)
    p,a,b = metrics(T,types)
    return (p-a,b-4*a), (p,a,b),T

circuits = [s for k in range(3,7) for s in combinations(range(6),k)]
circuits.remove((1,2,3,4))
circuits.insert(0,(1,2,3,4))
models = [(c,model(c)) for c in circuits]
best = [None,None]

def record(c,M,ids,prod,T):
    p,a,b = prod
    for j,gap in enumerate((p-a,b-4*a)):
        if gap >= 0:
            continue
        key = (len(ids),len(c),gap)
        if best[j] is None or key < best[j][0]:
            U,types,_,acts = M
            order = reconstruct(U,ids,acts)
            best[j] = (key,c,order,U,prod,
                       [tuple((m&T).bit_count() for m in t) for t in types])

for k in range(3):
    checked = Counter()
    for c,M in models:
        U,types,allw,acts = M
        seen = set()
        for ids in combinations(range(len(acts)),k):
            if len({acts[i][1][1] for i in ids}) < k:
                continue
            T = reduce(lambda t,i:t & acts[i][0],ids,allw)
            if T in seen:
                continue
            seen.add(T)
            p,a,b = metrics(T,types)
            checked['profiles'] += 1
            if a:
                checked['AC>0'] += 1
                checked['strong_fail'] += p<a
                checked['weak_fail'] += b<4*a
                record(c,M,ids,(p,a,b),T)
    print("extra atoms",k,dict(checked),flush=True)

rng = Random(26053)
for c,M in models:
    U,types,allw,acts = M
    for k in range(3,7):
        if all(z and z[0][0] < k for z in best):
            break
        for _ in range(2200):
            ids = rng.sample(range(len(acts)),k)
            if len({acts[i][1][1] for i in ids}) != k:
                continue
            gaps,prod,T = assess(M,ids)
            if min(gaps)<0:
                record(c,M,ids,prod,T)
print("Strong and weak witnesses (column integers encode binary vectors, order left to right):")
for row in best:
    print(row)
```
