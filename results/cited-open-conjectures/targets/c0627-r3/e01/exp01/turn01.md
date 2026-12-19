```python
from itertools import combinations, product
from collections import Counter
from math import comb, prod
import numpy as np

q = 9
pairs = [
    ((1,1,1,1,1), (-2,-1,0,1,1)),
    ((1,1,1,3,3), (1,-1,3,1,-1)),
]

def differences(u, v, x, y):
    residues = [(-a*x-b*y) % q for a,b in zip(u,v)]
    L = 5*q-x-y
    for D in product(*[(r,r-q) if r else (0,) for r in residues]):
        if sum(map(abs,D)) <= L and (L-sum(D)) % 2 == 0:
            yield D

def axis_caps(m):
    # The ten deficits from q-1 sum to m=c+d-5.
    bars = np.array(list(combinations(range(m+9),9)), dtype=np.int16)
    deficits = np.diff(bars, axis=1, prepend=np.full((len(bars),1),-1,np.int16),
                       append=np.full((len(bars),1),m+9,np.int16))-1
    return q-1-deficits[np.all(deficits < q, axis=1)]

def indexed_count(u,v,A,B,c,d):
    total = 0
    for x,y in product(range(c+1),range(d+1)):
        L = 5*q-x-y
        for D in differences(u,v,x,y):
            ways = {0:1}
            for a,b,z in zip(A,B,D):
                nxt = Counter()
                for j in range(max(0,-z),min(b,a-z)+1):
                    i = j+z
                    w = comb(a,i)*comb(b,j)
                    for n,t in ways.items():
                        if n+i+j <= L:
                            nxt[n+i+j] += t*w
                ways = nxt
            total += comb(c,x)*comb(d,y)*ways.get(L,0)
    return total

expected = sum((-1)**j*comb(12,j)*comb(2*q-7-j*q+11,11)
               for j in range((2*q-7)//q+1))
cache = {m:axis_caps(m) for m in range(2*q-6)}
for u,v in pairs:
    ds = {(x,y):list(differences(u,v,x,y)) for x,y in product(range(q),repeat=2)}
    hist = Counter()
    hardest = -1
    absent = 0
    first_absent = None
    for c,d in product(range(q),repeat=2):
        m = c+d-5
        if m < 0:
            continue
        caps = cache[m]
        for x,y in sorted(product(range(c+1),range(d+1)),key=lambda p:(sum(p),p)):
            if not len(caps):
                break
            L = 5*q-x-y
            for D in ds[x,y]:
                z = np.array(D,dtype=np.int16)
                A,B = caps[:,:5],caps[:,5:]
                hit = (np.all(A >= z,axis=1) & np.all(B >= -z,axis=1) &
                       (10*(q-1)-m-np.abs(A-B-z).sum(axis=1) >= L))
                n = int(hit.sum())
                if n:
                    hist[x+y] += n
                    if x+y > hardest:
                        hardest = x+y
                        extreme = tuple(map(int,caps[hit.argmax()]))+(c,d)
                        example_xyD = (x,y,D)
                    caps = caps[~hit]
                    if not len(caps):
                        break
        if len(caps):
            absent += len(caps)
            if first_absent is None:
                first_absent = tuple(map(int,caps[0]))+(c,d)
    assert sum(hist.values())+absent == expected
    test = first_absent if absent else extreme
    N = indexed_count(u,v,test[:5],test[5:10],*test[10:])
    assert (N == 0) == bool(absent)
    print("q, u, v:",q,u,v)
    print("cap tuples:",expected,"without a witness:",absent)
    print("least x+y histogram:",sorted(hist.items()))
    print("first absent or hardest tuple (A,B,c,d):",test,"exact N_45:",N)
    if not absent:
        print("witness (x,y,D) for hardest tuple:",example_xyD)
```

