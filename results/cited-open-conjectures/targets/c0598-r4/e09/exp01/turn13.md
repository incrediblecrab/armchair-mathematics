```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def pathcount(A,k,first=False):
    def dfs(i,r,d):
        opts = A[i]&r
        if d==1:
            return opts.bit_count()
        t = 0
        for j in bits(opts):
            t += dfs(j,r&~A[i],d-1)
            if first and t:
                break
        return t
    t = 0
    for i in range(len(A)):
        t += dfs(i,((1<<len(A))-1)^(1<<i),k-1)
        if first and t:
            return 1
    assert t%2==0
    return t//2

@lru_cache(None)
def bad5(rows):
    if max(s.bit_count() for s in rows)>2:
        return ()
    rem = 31
    ends = []
    while rem:
        f = c = rem & -rem
        while f:
            q = 0
            for i in bits(f):
                q |= rows[i]
            f = q & ~c
            c |= f
        e = list(i for i in bits(c) if rows[i].bit_count()<=1)
        if not e:
            return ()
        ends.append(e)
        rem ^= c
    if len(ends)>2:
        return ()
    return tuple(sum(1<<j for j in p) for p in product(*ends))

def project(m,S):
    return sum(((m>>v)&1)<<i for i,v in enumerate(S))

def signatures(A):
    cl = []
    for S in combinations(range(len(A)),5):
        U = sum(1<<i for i in S)
        ds = [(A[i]&U).bit_count() for i in S]
        if max(ds)>2 or sum(ds) not in (6,8):
            continue
        for f in bad5(tuple(project(A[i],S) for i in S)):
            cl.append((U,sum(1<<S[j] for j in bits(f))))
    return cl

def legal(m,cl):
    return all(m&u!=f for u,f in cl)

def exact(G,rob,k):
    n = len(G)
    H = sum(1<<r for r in rob)
    assert n<=64
    C = [s|(1<<i) for i,s in enumerate(G)]
    R = np.array([s&H for s in C],dtype=np.uint64)
    W = np.full((n,)*k,H,dtype=np.uint64)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        W &= ~R.reshape(dims)
    tab = []
    for base in range(0,n,8):
        t = [0]*256
        for m in range(1,256):
            j = base+(m&-m).bit_length()-1
            t[m] = t[m&(m-1)] | (C[j]&H if j<n else 0)
        tab.append(np.array(t,dtype=np.uint64))
    ns = [list(bits(s)) for s in C]
    width = max(map(len,ns))
    moves = np.array([p+[p[0]]*(width-len(p)) for p in ns])
    pos = tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    hist = []
    while True:
        t = W[pos]
        hist.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        V = np.zeros_like(W)
        for j,t in enumerate(tab):
            V |= t[(W>>(8*j))&255]
        for j in range(k):
            V = np.bitwise_and.reduce(np.take(V,moves,axis=j),axis=j+1)
        V &= W
        if np.array_equal(V,W):
            return W,hist
        W = V

# Allow unboundedly many shared vertices, not just one or two.
# Two outside masks that admit NEITHER edge choice cannot occur in
# the same completion. Every actual mask profile is contained in a
# maximal clique of this compatibility graph.
B = [12,12,3,3]
for m in (3,12,48,15,3,12):
    B = add(B,m)
assert pathcount(B,6)==0
cl = signatures(B)
types = []
for m in range(1024):
    if m&112 not in (0,48) or not legal(m,cl):
        continue
    if not m&48 and any((m&15)!=(B[i]&15) for i in bits(m&896)):
        continue
    types.append(m)
C = [s|(1<<i) for i,s in enumerate(B)]
nt = len(types)
ok = [[0]*nt for _ in types]
co = nx.Graph()
co.add_nodes_from(range(nt))
for j,m in enumerate(types):
    cj = [(u,f) for u,f in signatures(add(B,m)) if u&1024]
    for i in range(j+1):
        p = types[i]
        e = int(legal(p,cj))
        if (m&48 or p&48 or m&15==p&15) and legal(p|1024,cj):
            e |= 2
        ok[j][i] = ok[i][j] = e
        if i!=j and e:
            co.add_edge(i,j)
cliques = list(nx.find_cliques(co))
print("outside_types",nt,"incompatible_pairs",nt*(nt-1)//2-co.number_of_edges(),
      "maximal_profiles_by_size",dict(Counter(map(len,cliques))),flush=True)

# Named cops remain in the ten-vertex core for the upper-bound game.
P = list(combinations_with_replacement(range(10),2))
idx = {p:i for i,p in enumerate(P)}
move = [[idx[q] for q in {tuple(sorted(w)) for w in product(bits(C[a]),bits(C[b]))}]
        for a,b in P]
def upper(T):
    active = (1023^112) | sum(1<<(10+i) for i in T)
    reach = [s&(1023^112) for s in C]+[0]*nt
    cover = C[:]
    for i in T:
        m = types[i]
        ii = 1<<(10+i)
        reach[10+i] = ii|(m&(1023^112))
        for j in bits(m):
            cover[j] |= ii
            reach[j] |= ii
        for j in T:
            if ok[i][j]&2:
                reach[10+i] |= 1<<(10+j)
    W = [active&~(cover[a]|cover[b]) for a,b in P]
    hist = []
    while True:
        hist.append((sum(s.bit_count() for s in W),bool(W[idx[4,5]]&128)))
        if not hist[-1][1]:
            return False,hist
        @lru_cache(None)
        def dil(s):
            if not s:
                return 0
            b = s&-s
            return reach[b.bit_length()-1]|dil(s^b)
        N = [dil(s) for s in W]
        V = W[:]
        for i,L in enumerate(move):
            for d in L:
                V[i] &= N[d]
        if V==W:
            return True,hist
        W = V

# Independently turn the surviving profiles into actual graphs. The two
# canonical completions use respectively only forced edges, or every
# allowed edge. Also greedily realize induced subprofiles of each, keeping
# the base and discarding a type only when it would introduce an actual P6.
def realize(T,dense,reverse):
    A = B[:]
    ids = []
    seq = []
    for i in sorted(T,key=lambda i:(not bool(types[i]&48),types[i]),reverse=reverse):
        m = types[i]
        for z,j in enumerate(ids,10):
            if ok[i][j]==2 or dense and ok[i][j]&2:
                m |= 1<<z
        if not legal(m,signatures(A)) if len(A)<14 else pathcount(add(A,m),6,True):
            continue
        A = add(A,m)
        ids.append(i)
        seq.append(m)
    return A,tuple(seq)

def comp(A,mask,i):
    c = f = 1<<i
    while f:
        q = 0
        for j in bits(f):
            q |= A[j]
        f = q&mask&~c
        c |= f
    return c

R = Counter()
rounds = Counter()
live = []
for T in cliques:
    keep,hist = upper(T)
    rounds[len(hist)-1,keep] += 1
    if keep:
        live.append(T)
print("profiles_after_cop_relaxation",len(live),"rounds",dict(rounds),flush=True)

# Bound only the secondary finite-completion sampling, never the profile census.
live.sort(key=lambda T:(-len(T),sorted(T)))
seen = set()
best = None
for T in live[:24]:
    for dense,reverse in product((False,True),repeat=2):
        A,seq = realize(T,dense,reverse)
        if seq in seen:
            continue
        seen.add(seq)
        hmask = ((1<<len(A))-1)^112
        if comp(A,hmask,7)!=hmask or hmask.bit_count()<12:
            continue
        assert pathcount(A,6,True)==0
        W,hh = exact(A,list(bits(hmask)),2)
        R["exact_connected_completions"] += 1
        R["all_guarded_rows_survive"] += bool(W.all())
        root = bool(int(W[4,5])&128)
        R["root_xy_s"] += root
        dx = comp(A,hmask&~A[4],7)
        dy = comp(A,hmask&~A[5],7)
        assert dx&A[5] and dy&A[4]
        touch = bool((int(W[4,4])&dx)|(int(W[5,5])&dy))
        R["touched_xx_or_yy"] += touch
        if touch:
            G3,h3 = exact(A,range(len(A)),3)
            print("TOUCHED_COMPLETE",seq,"guarded",hh,"free_three",h3,
                  "P6",pathcount(A,6),"unrestricted_evasion",bool(G3.all()),flush=True)
        score = (touch,root,hh[-1][0],len(A))
        if best is None or score>best[0]:
            best = (score,seq,hh)
print("finite_completions",dict(R),"best_(score,append_masks,guarded_history)",best,flush=True)
```
