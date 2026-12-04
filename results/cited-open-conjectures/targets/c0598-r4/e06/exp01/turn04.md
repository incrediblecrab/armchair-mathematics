```python
from itertools import combinations, product, permutations
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def append(A, m):
    n = len(A)
    return [s | (((m >> v) & 1) << n) for v,s in enumerate(A)] + [m]

def path6(A):
    U = (1 << len(A)) - 1
    def dfs(v, allowed, depth):
        nxt = A[v] & allowed
        if depth == 5:
            return bool(nxt)
        rest = allowed & ~A[v] & ~(1 << v)
        return any(dfs(w, rest, depth+1) for w in bits(nxt))
    return any(dfs(v, U ^ (1 << v), 1) for v in range(len(A)))

def twin(A, S):
    G = A.copy()
    for v in S:
        G = append(G, G[v])
    return G

def component(B,a,b):
    U = ((1 << len(B))-1) & ~(B[a] | B[b])
    seen = todo = 64
    while todo:
        t = todo & -todo
        new = B[t.bit_length()-1] & U & ~seen
        todo = (todo ^ t) | new
        seen |= new
    return seen

pairs = ((0,2,4),(0,4,2),(2,4,0))
def guarded(B,R):
    W = [R & ~m for m in B]
    while True:
        reach = []
        for m in W:
            s = 0
            for r in bits(m):
                s |= B[r]
            reach.append(s)
        V = W.copy()
        for c in range(len(B)):
            for d in bits(B[c]):
                V[c] &= reach[d]
        if V == W:
            return W
        W = V

def confined(G):
    B = [m | (1 << i) for i,m in enumerate(G)]
    cases = []
    for a,b,c in pairs:
        R = component(B,a,b)
        W = guarded(B,R)
        cases.append((R,W,bool(W[c] & 64)))
    return cases

def full(G,p):
    n = len(G)
    U = (1 << n)-1
    B = [s | (1 << i) for i,s in enumerate(G)]
    near = [list(bits(m)) for m in B]
    tables = []
    for i in range(0,n,8):
        tab = np.zeros(256,dtype=np.uint32)
        for s in range(1,256):
            v = i+(s & -s).bit_length()-1
            tab[s] = int(tab[s & (s-1)]) | (B[v] if v<n else 0)
        tables.append(tab)
    W = np.full((n,)*p,U,dtype=np.uint32)
    for i in range(p):
        sh = [1]*p
        sh[i] = n
        W &= np.array([U ^ m for m in B],dtype=np.uint32).reshape(sh)
    counts = [int(np.count_nonzero(W))]
    while True:
        Q = np.zeros_like(W)
        for j,tab in enumerate(tables):
            Q |= tab[(W >> (8*j)) & 255]
        for j in range(p):
            F = np.moveaxis(Q,j,0)
            Q = np.moveaxis(np.stack([np.bitwise_and.reduce(F[vs],axis=0)
                                      for vs in near]),0,j)
        V = W & Q
        if np.array_equal(V,W):
            return bool(np.all(W)), counts, (bool(int(W[0,2,4]) & 64) if p==3 else None)
        W = V
        counts.append(int(np.count_nonzero(W)))

# Separate, possibly overlapping witness holes for the three pairs:
# false-twin expansion turns every doubly expanded edge into an induced C4.
# Start with the two forced root-34 escape types and name a neighbor of x
# in the third remainder. Permit all eight edge patterns among the escapes.
C = [(1 << ((v+1)%6)) | (1 << ((v-1)%6)) for v in range(6)]
base = append(append(C,34),64+18)
stats = Counter()
profiles = Counter()
cops = Counter()
survivors = []
for m in range(64):
    if m & 20:
        continue
    for yz,yw,zw in product(range(2),repeat=3):
        A = append(append(base,64+36+(yz<<7)),64+m+(yw<<7)+(zw<<8))
        stats["joint_bases"] += 1
        if path6(A):
            continue
        stats["P6_free_bases"] += 1
        G = twin(A,range(10))
        cases = confined(G)
        prof = tuple(s for _,_,s in cases)
        profiles[prof] += 1
        if all(prof):
            # An induced P6 cannot contain two false twins: P6 has no such pair.
            assert not path6(G)
            games = [full(G,p) for p in (1,2,3)]
            c = next((p for p in (1,2,3) if not games[p-1][0]),4)
            cops[c] += 1
            survivors.append(((m,yz,yw,zw),A))
print("root34",dict(stats),"guard_profiles",dict(profiles),
      "cop_numbers (4 means at least 4)",dict(cops),flush=True)

if survivors:
    # Minimize twins over all successful base graphs, by increasing order.
    found = None
    for k in range(11):
        for par,A in survivors:
            for S in combinations(range(10),k):
                G = twin(A,S)
                cases = confined(G)
                if all(s for _,_,s in cases):
                    found = par,S,G,cases
                    break
            if found:
                break
        if found:
            break
    par,S,G,cases = found
    assert not path6(G)
    from collections import deque
    def hole_path(R):
        for h in (4,5,6):
            for T in combinations(bits(R),h):
                mask = sum(1 << v for v in T)
                if not all((G[v] & mask).bit_count()==2 for v in T):
                    continue
                q = deque([(6,)])
                seen = {6}
                while q:
                    P = q.popleft()
                    u = P[-1]
                    if u in T:
                        reached = {u}
                        for _ in T:
                            reached.update(w for v in tuple(reached) for w in bits(G[v]&mask))
                        if len(reached)==h:
                            assert len(P)<=5
                            return T,P
                        break
                    for v in bits(G[u]&R):
                        if v not in seen:
                            seen.add(v)
                            q.append(P+(v,))
        raise ValueError("missing hole in robber component")
    print("base parameters",par,"duplicate vertices in order",S,
          "earlier-neighbor masks", [s & ((1<<i)-1) for i,s in enumerate(G)])
    for pair,(R,W,_) in zip(pairs,cases):
        print("guards/mobile",pair,"R",list(bits(R)),"hole-set and access path",hole_path(R),
              "guarded fixed point",W)
    print("unrestricted", {p:full(G,p) for p in (1,2,3)})
```
