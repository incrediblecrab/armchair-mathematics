```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
import numpy as np

# Independently verify the antipodal-guard closure. Build the P6 truth
# table by connectivity and degrees on all 32768 six-vertex graphs,
# rather than generating forbidden rows from ordered paths. Also measure
# how many of the C4 vertices the cops actually need as move destinations.
def eid(i,j):
    return j*(j-1)//2+i

path = np.zeros(32768,bool)
for g in range(32768):
    if g.bit_count()!=5:
        continue
    nb = [0]*6
    for i,j in combinations(range(6),2):
        if g>>eid(i,j)&1:
            nb[i] |= 1<<j
            nb[j] |= 1<<i
    if sorted(x.bit_count() for x in nb)!=[1,1,2,2,2,2]:
        continue
    seen = 1
    for _ in range(5):
        for i in range(6):
            if seen>>i&1:
                seen |= nb[i]
    path[g] = seen==63
assert path.sum()==360

C = {(0,5)}|{(i,i+1) for i in range(5)}
E10 = list(combinations(range(10),2))
def key(E,I):
    return sum(1<<eid(i,j) for i,j in combinations(range(len(I)),2)
               if (I[i],I[j]) in E)

# Bit positions 0..9 encode the first five vertices' internal edges.
# For four old vertices, the two ordered new rows occupy bits 6..9
# and 10..13, with their mandatory mutual edge in bit 14.
one = path[np.arange(1024)[:,None]+(np.arange(32)[None,:]<<10)]
two = path[np.arange(64)[:,None,None]+(np.arange(16)[None,:,None]<<6)
           +(np.arange(16)[None,None,:]<<10)+(1<<14)]
assert np.array_equal(two,two.transpose(0,2,1))

@lru_cache(None)
def sig(I):
    m = np.arange(1024)
    return sum(((m>>v)&1)<<i for i,v in enumerate(I))
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

V = range(10)
I4,I5,I6 = (list(combinations(V,k)) for k in (4,5,6))
P = list(combinations(V,3))
pms = np.array([sum(1<<v for v in q) for q in P])
Q = np.array(P)
wsets = sorted(range(16),key=lambda s:(s.bit_count(),s))
starts = {s:np.flatnonzero((pms & ~((s<<6)|63))==0) for s in wsets}

def certify(E,S):
    masks = np.arange(1024)
    valid = np.zeros(1024,bool)
    for h in range(4):
        clique = sum(1<<v for v in V if S[v]==h)
        valid |= masks&clique==clique
    for I in I5:
        t = one[key(E,I)]
        if t.any():
            valid &= ~t[sig(I)]
    rows = np.flatnonzero(valid)
    legal = np.ones((len(rows),len(rows)),bool)
    for I in I4:
        t = two[key(E,I)]
        if t.any():
            v = sig(I)[rows]
            legal &= ~t[v[:,None],v[None,:]]
    next_rows = list(map(pack,legal))
    D = [pack((rows&m)==0) for m in pms]
    adj = np.eye(10,dtype=bool)
    for u,v in E:
        adj[u,v] = adj[v,u] = True
    M = np.zeros((len(P),len(P)),bool)
    for a,b,c in permutations(range(3)):
        M |= (adj[Q[:,0,None],Q[None,:,a]] & adj[Q[:,1,None],Q[None,:,b]] &
              adj[Q[:,2,None],Q[None,:,c]])
    @lru_cache(None)
    def back(dst):
        return sum(1<<i for i,N in enumerate(next_rows) if N&dst)
    for s in wsets:
        J = starts[s]
        U = [D[i] for i in J]
        if not all(U):
            return s.bit_count(),0
        T = M[np.ix_(J,J)]
        for depth in (1,2):
            B = [back(v) for v in U]
            U = U.copy()
            for i,opts in enumerate(T):
                for j in np.flatnonzero(opts):
                    U[i] &= B[j]
                if not U[i]:
                    return s.bit_count(),depth
    return None

colorings = [(0,0,1,1,2,2),(0,0,1,1,2,3),(0,0,1,2,2,3)]
for S in colorings:
    J,K = sorted(set(range(4))-{S[0],S[3]})
    cls = S+(J,J,K,K)
    def opts(h):
        own = sum(1<<i for i,c in enumerate(S) if c==h)
        return [r for r in range(64) if not r&9 and r&own==own]
    histogram = Counter()
    open_cases = []
    for a,b,c,d in product(opts(J),opts(J),opts(K),opts(K)):
        if (a,c)>(b,d):
            continue
        rs = a,b,c,d
        E = C|{(6,7),(8,9),(6,8),(7,9)}|{
            (i,v) for v,r in enumerate(rs,6) for i in range(6) if r>>i&1}
        if any(path[key(E,I)] for I in I6):
            histogram["P6"] += 1
            continue
        outcome = certify(E,cls)
        if outcome is None:
            open_cases.append(rs)
        else:
            histogram[outcome] += 1
    print("C6 colors:",S,"templates by (minimum witness destinations, depth):",
          dict(histogram),"unclosed:",open_cases,flush=True)
    assert open_cases==[(54,54,54,54)]
```
