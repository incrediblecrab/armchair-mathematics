```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def comps(A,m):
    while m:
        f = c = m & -m
        while f:
            a = 0
            for i in bits(f):
                a |= A[i]
            f = a & m & ~c
            c |= f
        yield c
        m ^= c

def paths(A,k,first=False):
    def dfs(i,remaining,d):
        opts = remaining & A[i]
        if d==1:
            return opts.bit_count()
        later = remaining & ~A[i]
        t = 0
        for j in bits(opts):
            t += dfs(j,later,d-1)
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

def game2(G,h,blown):
    # Every blown block is an independent triple. A block is unsafe
    # precisely when a cop is in a neighboring block, or at its singleton.
    # An entering robber can choose an unoccupied copy. For a passing
    # robber, no cop can land on its current copy from a safe state.
    n = len(G)
    H = (1<<h)-1
    cover = [(s | ((1<<i) & ~blown))&H for i,s in enumerate(G)]
    W = [[H&~(a|b) for b in cover] for a in cover]
    move = [list(bits(s|(1<<i))) for i,s in enumerate(G)]
    close = [(s|(1<<i))&H for i,s in enumerate(G[:h])]
    lookup = {0:0}
    def dil(m):
        if m not in lookup:
            b = m & -m
            lookup[m] = dil(m^b) | close[b.bit_length()-1]
        return lookup[m]
    hist = []
    while True:
        t = [W[i][j].bit_count() for i in range(n) for j in range(i,n)]
        hist.append((sum(t),len(t)-t.count(0),min(t)))
        R = [[dil(s) for s in row] for row in W]
        T = []
        for P in move:
            row = R[P[0]][:]
            for p in P[1:]:
                row = [a&b for a,b in zip(row,R[p])]
            T.append(row)
        V = [[W[i][j] for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i,n):
                s = V[i][j]
                for q in move[j]:
                    s &= T[i][q]
                    if not s:
                        break
                V[i][j] = V[j][i] = s
        if W==V:
            return W,hist
        W = V

def expand(G,h):
    blocks = []
    pos = 0
    for i in range(len(G)):
        size = 3 if i<h else 1
        blocks.append(((1<<size)-1)<<pos)
        pos += size
    return [sum(blocks[j] for j in bits(s)) for i,s in enumerate(G)
            for _ in bits(blocks[i])]

def rooted(A,x,y):
    return add(add(add(A,x),y),3<<len(A))

stats = {h:Counter() for h in range(4,8)}
hardlist = []
examples = {}
for g in nx.graph_atlas_g():
    h = len(g)
    if not 4<=h<=7 or not nx.is_connected(g):
        continue
    A = [sum(1<<j for j in g[i]) for i in range(h)]
    if paths(A,6,True):
        continue
    c = stats[h]
    c["P6_free_quotients"] += 1
    F = (1<<h)-1
    if not game2(A,h,F)[1][-1][2]:
        continue
    c["guarded_hard_without_gateways"] += 1
    hard = []
    legal = 0
    for m in range(1,F):
        B = add(A,m)
        if paths(add(B,1<<h),6,True):
            continue
        legal += 1
        if any(m|s==F for s in A):
            continue
        if game2(B,h,F)[1][-1][2]:
            hard.append(m)
    c["single_masks_hard"] += len(hard)
    if hard:
        hardlist.append((nx.to_graph6_bytes(g,header=False).strip().decode(),legal,hard))
    for a,b in combinations(hard,2):
        X,Y = a&~b,b&~a
        if not X or not Y:
            continue
        c["incomparable_hard"] += 1
        U = F&~(a|b)
        if not U or any(0 < (A[p]&u) < u
                        for u in comps(A,U) for p in bits(X|Y)):
            continue
        c["uniform"] += 1
        G = rooted(A,a,b)
        if paths(G,6,True):
            continue
        c["joint_P6_free"] += 1
        W,hist = game2(G,h,F)
        if not hist[-1][2]:
            continue
        c["all_rows_survive"] += 1
        touch = []
        for x,y,i in [(a,b,h),(b,a,h+1)]:
            if x.bit_count()<y.bit_count():
                continue
            D = sum(z for z in comps(A,F^x) if z&y)
            touch.append((x,y,W[i][i]&D))
        touched = any(t[-1] for t in touch)
        c["touched_surviving_D"] += touched
        if touched not in examples:
            E = expand(G,h)
            WW,hh = game2(E,3*h,0)
            for i,j in combinations_with_replacement(range(len(E)),2):
                project = lambda u: u//3 if u<3*h else u-2*h
                near = W[project(i)][project(j)]
                observed = sum(1<<r for r in range(h) if WW[i][j]&(7<<(3*r)))
                assert observed==near
            examples[touched]=(A,a,b,touch,hist,hh,paths(E,6),
                               paths(E,5),max(s.bit_count() for s in E))
for h,c in stats.items():
    print("base_order",h,"expanded_H",3*h,dict(c))
print("quotients_with_hard_masks",len(hardlist),"first_20",hardlist[:20])
print("verified seed representatives",examples)
```
