```python
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
import numpy as np
from scipy.optimize import linear_sum_assignment

# Label i+5j = i+jz, z^2=2. Permutation arrays give images.
F = range(25)
I = np.arange(25, dtype=np.uint8)
A = np.array([[(x%5+y%5)%5 + 5*((x//5+y//5)%5) for y in F] for x in F], dtype=np.uint8)
M = np.array([[(x%5*(y%5)+2*(x//5)*(y//5))%5
               + 5*((x%5*(y//5)+(x//5)*(y%5))%5) for y in F] for x in F], dtype=np.uint8)
neg = np.array([next(y for y in F if A[x,y] == 0) for x in F], dtype=np.uint8)
inv = [0] + [next(y for y in F if M[x,y] == 1) for x in range(1,25)]
pairs = list(combinations(F,2))
T = np.tile(I,(300,1))
H = np.empty_like(T)
Y = M[5]
def parity(p):
    return sum(int(p[i] > p[j]) for i,j in pairs) % 2

assert parity(Y) == 1
for k,(u,v) in enumerate(pairs):
    T[k,[u,v]] = [v,u]
    d, m = A[v,neg[u]], M[3,A[u,v]]
    a = inv[M[d,d]]
    # Normalize all centers by right multiplication by y^-1.
    # The proposed center becomes t h, with h = y b_t y^-1.
    H[k] = M[a,A[I,m]]
    b = A[M[a,I], M[5,M[a,m]]]
    assert np.array_equal(Y[H[k]], b[Y])
assert len({h.tobytes() for h in H}) == 300 and all(parity(h)==0 for h in H)
minmove = min(np.count_nonzero(h!=I) for h in H if np.any(h!=I))
HI = np.argsort(H,axis=1).astype(np.uint8)
def conjugates(p):
    return np.take_along_axis(H,p[HI],axis=1)  # all h^-1 p h

# phase[p]=k denotes the actual even center p H[k] Y.
# p indexes pH; conjugates(p)[k] indexes H p H[k], in normalized coordinates.
phase = {p.tobytes():k for k,p in enumerate(T)}
right = {conjugates(p)[k].tobytes() for k,p in enumerate(T)}
bycolor = [[p.tobytes()] for p in T]
assert len(right) == 300
print("seed: distinct offsets, pH, HpH[k]; minimum nonidentity H support:",
      len(H),len(phase),len(right),minmove,flush=True)

# Couple all odd coset rows w yH with w even on the prime subfield {0,...,4}.
# The nonidentity rows include shared 3-cycle, double-swap and 5-cycle constraints.
W = []
for v in permutations(range(5)):
    p = I.copy()
    p[:5] = v
    if parity(p)==0:
        W.append(p)
W.sort(key=lambda p:(np.count_nonzero(p!=I),p.tobytes()))
assert len(W)==60 and np.array_equal(W[0],I)
rng = np.random.Generator(np.random.PCG64(250300))
passed = 1
repairs = 0
for w in W[1:]:
    P = w[T]  # p=t w, so t p=w
    old = [phase.get(p.tobytes(),-1) for p in P]
    used = [k for k in old if k>=0]
    assert len(set(used))==len(used)
    fresh = P[np.array(old)<0]
    free = np.array(sorted(set(range(300))-set(used)))
    n = len(free)
    assert len(fresh)==n
    # Compare only centers of the same color. For different colors a
    # collision would make a nonidentity affine move at most 18 points.
    maxk = max(len(bycolor[k]) for k in free)
    prior = np.full((maxk,25,n),255,dtype=np.uint8)
    for j,k in enumerate(free):
        q = np.frombuffer(b''.join(bycolor[k]),dtype=np.uint8).reshape(-1,25)
        prior[:len(q),:,j] = q
    rk = []
    ok = np.empty((n,n),dtype=bool)
    for i,p in enumerate(fresh):
        keys = [v.tobytes() for v in conjugates(p)[free]]
        rk.append(keys)
        # Two distinct odd p,q conflict exactly when their Hamming distance is 3 or 4.
        dist = np.sum(prior!=p[None,:,None],axis=1,dtype=np.uint8)
        ok[i] = (dist.min(axis=0)>4) & np.array([key not in right for key in keys])
    cost = rng.integers(0,1<<22,size=(n,n),dtype=np.int64)
    bad = 1<<42
    cost[~ok] = bad
    while True:
        ii,jj = linear_sum_assignment(cost)
        if np.any(cost[ii,jj]==bad):
            break
        seen = set()
        cuts = []
        for i,j in zip(ii,jj):
            key = rk[i][j]
            if key in seen:
                cuts.append((i,j))
            seen.add(key)
        if not cuts:
            break
        for i,j in cuts:
            cost[i,j] = bad
        repairs += len(cuts)
    if np.any(cost[ii,jj]==bad):
        print("greedy extension stopped at",w[:5].tolist(),
              "(not an infeasibility certificate)",flush=True)
        break
    for i,j in zip(ii,jj):
        p,k = fresh[i].tobytes(),int(free[j])
        phase[p] = k
        bycolor[k].append(p)
        right.add(rk[i][j])
    passed += 1
    if passed%15==0:
        print("completed rows, centers:",passed,len(phase),flush=True)

# Independent product certificate: enumerate every T-product within each
# affine offset, then certify separation BETWEEN offsets by the support bound.
L = Counter()
R = Counter()
total = 0
maxsupport = 0
rcheck = set()
for k,raw in enumerate(bycolor):
    ps = np.frombuffer(b''.join(raw),dtype=np.uint8).reshape(-1,25)
    for p in ps:
        assert phase[p.tobytes()]==k
        rcheck.add(H[k][p[HI[k]]].tobytes())
    prods = ps[:,T].reshape(-1,25)
    maxsupport = max(maxsupport,int(np.count_nonzero(prods!=I,axis=1).max()))
    prodset = {v.tobytes() for v in prods}
    assert len(prodset)==len(ps)*300
    total += len(prodset)
    for i,w in enumerate(W):
        L[i] += int(w.tobytes() in prodset)
        # H w Y contains H[k] w Y = (H[k] w H[k]^-1) H[k] Y.
        R[i] += int(HI[k][w[H[k]]].tobytes() in prodset)
assert 2*maxsupport < minmove
assert len(rcheck)==len(right)==len(phase) and rcheck==right
assert all(L[i]==300 for i in range(passed))
assert total==300*len(phase)
digest = sha256(b''.join(p+phase[p].to_bytes(2,'little') for p in sorted(phase))).hexdigest()
print("certified centers, distinct products, max sparse product support:",len(phase),total,maxsupport)
print("left row occupancies (occupancy: number of rows):",sorted(Counter(L.values()).items()))
print("right row occupancies:",sorted(Counter(R.values()).items()))
print("right-coset repairs, phase SHA256:",repairs,digest)
```
