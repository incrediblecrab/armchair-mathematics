```python
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
import numpy as np
from scipy.optimize import linear_sum_assignment

# Work after removing the final factor Y: a center is p h_k Y.
# Inverting p h_k gives p' h_k^-1, where p' = h_k^-1 p^-1 h_k.
# Thus the SAME row solver can enforce both orientations.
I = np.arange(25, dtype=np.uint8)
A = np.array([[(x%5+y%5)%5 + 5*((x//5+y//5)%5) for y in range(25)]
              for x in range(25)], dtype=np.uint8)
M = np.array([[(x%5*(y%5)+2*(x//5)*(y//5))%5
               + 5*((x%5*(y//5)+(x//5)*(y%5))%5) for y in range(25)]
              for x in range(25)], dtype=np.uint8)
neg = np.argmax(A==0, axis=1)
recip = np.argmax(M==1, axis=1)
uv = np.array(list(combinations(range(25),2)))
u,v = uv.T
T = np.tile(I,(300,1))
T[np.arange(300),u], T[np.arange(300),v] = v,u
d = A[v,neg[u]]
m = M[3,A[u,v]]
a = recip[M[d,d]]
H = M[a[:,None],A[I,m[:,None]]]
HI = np.argsort(H,axis=1).astype(np.uint8)
G = (H,HI)
Y = M[5]
assert np.min(np.count_nonzero(H[np.any(H!=I,axis=1)]!=I,axis=1)) == 24
assert len(set(map(bytes,H))) == 300
assert np.all(np.sum(H[:,u]>H[:,v],axis=1)%2==0) and np.sum(Y[u]>Y[v])%2==1

def opp(pinv, ks, s):
    return np.take_along_axis(G[s][ks],pinv[G[1-s][ks]],axis=1)

D = [{},{}]
for k,p in enumerate(T):
    D[0][bytes(p)] = k
    D[1][bytes(opp(p,[k],0)[0])] = k
assert len(D[0])==len(D[1])==300
W = []
for pi in permutations(range(5)):
    w = I.copy()
    w[:5] = pi
    if np.sum(w[u]>w[v])%2==0:
        W.append(w)
W.sort(key=lambda w:(np.count_nonzero(w!=I),bytes(w)))
rng = np.random.Generator(np.random.PCG64(250301))
cuts = [0,0]
fixed = [Counter(),Counter()]
def solve(w,s):
    P = w[T]
    old = np.array([D[s].get(bytes(p),-1) for p in P])
    used = old[old>=0]
    assert len(set(used)) == len(used)
    rows = np.flatnonzero(old<0)
    ks = np.setdiff1d(np.arange(300),used)
    fixed[s][len(used)] += 1
    if not len(ks):
        return True
    # Block old same-phase centers within transposition distance two.
    # Swapping entries i,j of w changes only those two Hamming comparisons.
    prior = np.frombuffer(b''.join(D[s]),dtype=np.uint8).reshape(-1,25)
    pk = np.fromiter(D[s].values(),dtype=np.int16)
    dist = np.count_nonzero(prior!=w,axis=1)
    near = np.flatnonzero((dist<=6)&np.isin(pk,ks))
    ok = np.ones((300,300),dtype=bool)
    for start in range(0,len(near),512):
        sl = near[start:start+512]
        q = prior[sl]
        after = (dist[sl,None].astype(np.int8) + (q[:,u]!=w[v]) + (q[:,v]!=w[u])
                 - (q[:,u]!=w[u]) - (q[:,v]!=w[v]))
        j,t = np.nonzero(after<=4)
        ok[t,pk[sl[j]]] = False
    ok = ok[np.ix_(rows,ks)]
    keys = []
    for i,pi in enumerate(np.argsort(P[rows],axis=1).astype(np.uint8)):
        rr = list(map(bytes,opp(pi,ks,s)))
        keys.append(rr)
        ok[i] &= np.fromiter((r not in D[1-s] for r in rr),bool,count=len(rr))
    cost = rng.integers(0,1<<22,size=ok.shape,dtype=np.int64)
    bad = 1<<43
    cost[~ok] = bad
    while True:
        ii,jj = linear_sum_assignment(cost)
        if np.any(cost[ii,jj]==bad):
            return False
        seen = set()
        dup = []
        for i,j in zip(ii,jj):
            r = keys[i][j]
            if r in seen:
                dup.append((i,j))
            seen.add(r)
        if not dup:
            break
        for i,j in dup:
            cost[i,j] = bad
        cuts[s] += len(dup)
    for i,j in zip(ii,jj):
        p,r,k = bytes(P[rows[i]]),keys[i][j],int(ks[j])
        assert p not in D[s] and r not in D[1-s]
        D[s][p] = D[1-s][r] = k
    return True

passed = [{bytes(I)},{bytes(I)}]
stop = False
for i,w in enumerate(W[1:],1):
    for s in (i%2,1-i%2):
        if not solve(w,s):
            print("greedy stall (not UNSAT):",i,w[:5].tolist(),s,flush=True)
            stop = True
            break
        passed[s].add(bytes(w))
    if stop:
        break
    if i%15==0:
        print("nonidentity rows completed on BOTH sides, centers:",i,len(D[0]),flush=True)

# Recompute the actual T-products per phase, independent of matching costs.
# Products for different phases cannot coincide: their two sparse factors
# together move fewer points than a nonidentity affine permutation.
groups = [[] for _ in range(300)]
for p,k in D[0].items():
    groups[k].append(p)
L,R = Counter(),Counter()
seen_inverse = {}
total = maxsupp = 0
for k,raw in enumerate(groups):
    ps = np.frombuffer(b''.join(raw),dtype=np.uint8).reshape(-1,25)
    pi = np.argsort(ps,axis=1).astype(np.uint8)
    for r in H[k][pi[:,HI[k]]]:
        assert bytes(r) not in seen_inverse
        seen_inverse[bytes(r)] = k
    products = ps[:,T].reshape(-1,25)
    maxsupp = max(maxsupp,int(np.count_nonzero(products!=I,axis=1).max()))
    S = set(map(bytes,products))
    assert len(S)==300*len(ps)
    total += len(S)
    for w in W:
        L[bytes(w)] += bytes(w) in S
        # The inverse row wH corresponds to H w^-1 before multiplying by Y.
        wi = np.argsort(w).astype(np.uint8)
        R[bytes(w)] += bytes(HI[k][wi[H[k]]]) in S
assert 2*maxsupp<24 and seen_inverse==D[1]
assert all(L[b]==300 for b in passed[0]) and all(R[b]==300 for b in passed[1])
assert total==len(D[0])*300
print("certified centers / distinct T-products / max sparse product support:",
      len(D[0]),total,maxsupp)
print("occupancy histograms, wH and inverse wH:",sorted(Counter(L.values()).items()),
      sorted(Counter(R.values()).items()))
print("preassigned slots per row, each orientation:",[sorted(c.items()) for c in fixed])
print("duplicate-edge repairs:",cuts)
# Determine exactly how many points remain to complete every touched H-double
# coset. For sparse representatives, these are just H-conjugation orbits.
pending = set(D[0])
stats = Counter()
while pending:
    p = np.frombuffer(min(pending) if len(pending)<10 else next(iter(pending)),dtype=np.uint8)
    orbit = set(map(bytes,np.take_along_axis(H,p[HI],axis=1)))
    occ = len(orbit & pending)
    pending.difference_update(orbit)
    stats[len(orbit),occ] += 1
print("touched double cosets / saturated / total slots / vacancies:",
      sum(stats.values()),sum(n for (b,c),n in stats.items() if b==c),
      sum(b*n for (b,c),n in stats.items()),sum((b-c)*n for (b,c),n in stats.items()))
print("phase sha256:",sha256(b''.join(p+D[0][p].to_bytes(2,'little')
                                      for p in sorted(D[0]))).hexdigest())
```
