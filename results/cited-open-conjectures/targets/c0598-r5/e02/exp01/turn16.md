```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

# Test the possible terminal argument: park guards at antipodes 0,3
# of a C6. If a surviving C4 is not completely adjacent to vertex 1,
# try to certify capture in at most two rounds on the named template.
# If *every* C4 is completely adjacent to 1, the remaining two-clique
# graph has a different, order-independent capture strategy.
C = set((i,i+1) for i in range(5)) | {(0,5)}
def normalize(s):
    d = {}
    return tuple(d.setdefault(v,len(d)) for v in s)
def canonical(s):
    return min(normalize([s[(i*d+a)%6] for i in range(6)])
               for d in (-1,1) for a in range(6))
colorings = sorted({canonical(s) for s in product(range(4),repeat=6)
                    if all(s[i]!=s[j] or (i,j) in C for i,j in combinations(range(6),2))})

def adjacency(n,E):
    A = [0]*n
    for i,j in E:
        A[i] |= 1<<j
        A[j] |= 1<<i
    return A

def has_p6(A):
    def dfs(v,unused,left):
        possible = A[v]&unused
        if left==1:
            return bool(possible)
        keep = unused&~A[v]
        while possible:
            b = possible&-possible
            possible -= b
            if dfs(b.bit_length()-1,keep,left-1):
                return True
        return False
    return any(dfs(v,((1<<len(A))-1)^(1<<v),5) for v in range(len(A)))

def code(E):
    return sum(1<<(j*(j-1)//2+i) for i,j in E)
# Directed pattern tables: keep the current and next robber ordered.
one,two = defaultdict(set),defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    def part(q):
        return code((i,j) for i,j in E if j<q)
    def row(q,v):
        return sum(1<<i for i in range(q) if (i,v) in E)
    one[part(5)].add(row(5,5))
    if (4,5) in E:
        two[part(4)].add((row(4,4),row(4,5)))
assert all({(v,u) for u,v in Z}==Z for Z in two.values())

n = 10
V = range(n)
masks = np.arange(1<<n)
def subcode(A,I):
    return code((i,j) for i,j in combinations(range(len(I)),2) if A[I[i]]>>I[j]&1)
@lru_cache(None)
def sig(I):
    return sum(((masks>>v)&1)<<i for i,v in enumerate(I))
P = list(combinations(V,3))
p_masks = [sum(1<<v for v in t) for t in P]
I4,I5 = list(combinations(V,4)),list(combinations(V,5))
perm3 = list(permutations(range(3)))
Q = np.array(P)
def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

def test(A,sides):
    cl = [sum(1<<v for v in V if sides[v]==h) for h in range(4)]
    valid = np.logical_or.reduce([(masks&m)==m for m in cl])
    for I in I5:
        B = one.get(subcode(A,I))
        if B:
            valid &= ~np.isin(sig(I),list(B))
    rows = np.flatnonzero(valid)
    D = [pack((rows&m)==0) for m in p_masks]
    if not all(D):
        return 0
    legal = np.ones((len(rows),len(rows)),bool)
    for I in I4:
        B = two.get(subcode(A,I))
        if B:
            tab = np.ones((16,16),bool)
            for u,v in B:
                tab[u,v] = False
            t = sig(I)[rows]
            legal &= tab[t[:,None],t[None,:]]
    replies = list(map(pack,legal))
    edge = np.array([[i==j or bool(A[i]>>j&1) for j in V] for i in V])
    reach = np.zeros((len(P),len(P)),bool)
    for a,b,c in perm3:
        reach |= (edge[Q[:,0,None],Q[None,:,a]] & edge[Q[:,1,None],Q[None,:,b]] &
                  edge[Q[:,2,None],Q[None,:,c]])
    moves = [np.flatnonzero(r) for r in reach]
    for depth in (1,2):
        pre = {dst:sum(1<<i for i,r in enumerate(replies) if r&dst) for dst in set(D)}
        nxt = D.copy()
        for i,opts in enumerate(moves):
            for j in opts:
                nxt[i] &= pre[D[j]]
                if not nxt[i]:
                    return depth
        D = nxt
    return None

print("C6 clique colorings:",colorings,flush=True)
for s in colorings:
    J,K = sorted(set(range(4))-{s[0],s[3]})
    sides = s+(J,J,K,K)
    prechecked = [m for m in range(64) if not m&9 and
                  not has_p6(adjacency(7,C|{(i,6) for i in range(6) if m>>i&1}))]
    def opts(h):
        need = sum(1<<i for i in range(6) if s[i]==h)
        return [r for r in prechecked if r&need==need]
    L,R = opts(J),opts(K)
    base = C|{(6,7),(8,9),(6,8),(7,9)}
    hist = Counter()
    survivors = []
    for a,b,c,d in product(L,L,R,R):
        if (a,c)>(b,d):
            continue
        rs = a,b,c,d
        E = base | {(i,j) for j,r in enumerate(rs,6) for i in range(6) if r>>i&1}
        A = adjacency(n,E)
        if has_p6(A):
            hist["induced P6"] += 1
            continue
        depth = test(A,sides)
        if depth is None:
            survivors.append(rs)
        else:
            hist[depth] += 1
    print(s,"branches modulo simultaneous matching flip:",dict(hist),
          "two-round survivors:",survivors,flush=True)
    assert survivors==[(54,54,54,54)]  # 54 = bits 1,2,4,5

# Check the terminal two-clique strategy independently on all 4-by-4
# cross matrices. Vertices of a C4 are precisely rows (or columns)
# incomparable with some other row (or column). If no greatest row or
# column exists, every vertex is dominated in its own clique by such
# a C4 vertex. Thus the third cop on vertex 1 can move to a vertex
# dominating the robber's entire closed neighborhood in the safe graph.
def greatest(X):
    return any(all((v&~u)==0 for v in X) for u in X)
def witness_dominators(X):
    on_c4 = [u for u in X if any((u&~v) and (v&~u) for v in X)]
    return all(any((v&~u)==0 for u in on_c4) for v in X)
branches = Counter()
for mat in range(1<<16):
    rows = [(mat>>(4*i))&15 for i in range(4)]
    cols = [sum(((v>>i)&1)<<j for j,v in enumerate(rows)) for i in range(4)]
    if greatest(rows) or greatest(cols):
        branches["greatest neighborhood: runner suffices without hub"] += 1
    else:
        assert witness_dominators(rows) and witness_dominators(cols)
        branches["hub reaches a dominator on a C4 for every robber"] += 1
print("terminal strategy check, all 65536 cross matrices:",dict(branches))
```
