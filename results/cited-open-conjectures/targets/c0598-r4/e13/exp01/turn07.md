```python
from itertools import combinations, combinations_with_replacement
from functools import reduce
from operator import or_
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def from_masks(ms):
    A = [34,5,10,20,40,17]
    for m in ms:
        u = len(A)
        assert m < 1<<u
        A.append(m)
        for v in bits(m):
            A[v] |= 1<<u
    return A

def induced(A,vs):
    return [sum(1<<j for j,v in enumerate(vs) if (A[u]>>v)&1) for u in vs]

def connected(A):
    seen = 1
    while True:
        t = reduce(or_,(A[v] for v in bits(seen)),seen)
        if t==seen:
            return seen.bit_count()==len(A)
        seen = t

def path_count(A,k):
    def dfs(first,last,available,left):
        if left==1:
            return (A[last] & available & ~((2<<first)-1)).bit_count()
        return sum(dfs(first,v,available & ~A[last] & ~(1<<v),left-1)
                   for v in bits(available & A[last]))
    return sum(dfs(i,i,((1<<len(A))-1)^(1<<i),k-1) for i in range(len(A)))

def game(A,k,cops):
    n = len(A)
    assert n<=64
    U = (1<<n)-1
    N = [a|(1<<i) for i,a in enumerate(A)]
    nc = len(cops)
    dims = (nc,)*k
    W = np.full(dims,U,dtype=np.uint64)
    moves = [[j for j,v in enumerate(cops) if (N[u]>>v)&1] for u in cops]
    for i in range(k):
        sh = [1]*k
        sh[i] = nc
        W &= np.array([U^N[c] for c in cops],dtype=np.uint64).reshape(sh)
    reps = tuple(zip(*combinations_with_replacement(range(nc),k)))
    hist = []
    while True:
        roots = None if k!=3 else sum(
            bool(int(W[tuple((a-j)%6 for a in (1,2,3))]) & (1<<((5-j)%6)))
            for j in range(6))
        states = W[reps]
        hist.append((int(np.count_nonzero(states)),sum(int(w).bit_count() for w in states),roots))
        vals,inv = np.unique(W,return_inverse=True)
        reach = [reduce(or_,(N[u] for u in bits(int(w))),0) for w in vals]
        Z = np.array(reach,dtype=np.uint64)[inv].reshape(dims)
        for axis in range(k):
            Z = np.stack([np.bitwise_and.reduce(np.take(Z,js,axis=axis),axis=axis)
                          for js in moves],axis=axis)
        Z &= W
        if np.array_equal(Z,W):
            return hist
        W = Z

def kneser(s):
    # The six edges of this K_{2,3}, in this order, induce C6 in KG(s,2).
    vs = [(0,2),(1,3),(0,4),(1,2),(0,3),(1,4)]
    vs += [e for e in combinations(range(s),2) if e not in vs]
    A = [sum(1<<j for j,f in enumerate(vs) if set(e).isdisjoint(f)) for e in vs]
    assert induced(A,list(range(6)))==from_masks([])
    return A,vs

A27 = from_masks([11,77,17,210,467,724,4053,6358,15897,30938,21986,65508,
                  128997,325606,196392,2096937,4128746,7536620,16711729,33445362,
                  65076724])
A61 = from_masks([36,0,5,9,274,532,1045,4887,540,26653,45858,42532,46629,46886,
                  64552,322858,1047339,6356524,15728173,30211886,57714228,117243957,
                  201111350,469826616,1006558010,1005780540,3221159742,7975646784,
                  8052014153,6971914570,8049392971,111131196493,178770606414,
                  523449138511,558345683025,781415527250,712964552531,1090921608022,
                  17592186025559,27169963047770,34875134434139,139483357736541,
                  139637976727390,562941363486820,1090710702864231,2250158589869161,
                  4397736736587627,9006485752249453,18014397969398126,35982307219125106,
                  71731829358441331,144115186666476406,288230066914066041,
                  288230066913966970,1080859512522407548])

def inspect(label,A):
    print(label,"order",len(A),"connected",connected(A),"induced P6",path_count(A,6),
          "cycle-only",game(A,3,list(range(6))),flush=True)
    for k in (1,2,3):
        print("  unrestricted",k,game(A,k,list(range(len(A)))),flush=True)

inspect("joint support representative",A61)
pool = [("27",A27),("61",A61)]
for s in (5,6,7,8):
    A,vs = kneser(s)
    inspect("KG(%d,2)"%s,A)
    pool.append(("KG%d"%s,A))

# Find a small concrete witness for indefinite joint rotations, not merely
# consistent masks. Test *all* cycle-cop moves, including both relays and
# the pincer, forever. Then determine exactly which single extra named cop
# vertices destroy the six-root certificate.
import random
rng = random.Random(641)
best = (100,None,None)
for label,A in pool:
    if game(A,3,list(range(6)))[-1][2]!=6:
        continue
    for trial in range(8):
        vs = list(range(len(A)))
        order = vs[6:]
        rng.shuffle(order)
        for u in order:
            cand = [v for v in vs if v!=u]
            J = induced(A,cand)
            if connected(J) and game(J,3,list(range(6)))[-1][2]==6:
                vs = cand
        H = induced(A,vs)
        if len(vs)<best[0]:
            best = len(vs),H,(label,vs)
    print("smallest so far",best[0],"after",label,flush=True)
n,H,origin = best
print("best origin",origin,"earlier masks",[H[i]&((1<<i)-1) for i in range(6,n)])
inspect("reduced closed-rotation witness",H)
for i in range(6,n):
    h = game(H,3,list(range(6))+[i])
    print("extra named cop vertex",i,"surviving rotation roots by deletion",[z[2] for z in h])
```
