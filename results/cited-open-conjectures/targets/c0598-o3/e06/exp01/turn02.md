```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def verts(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def paths(adj, k):
    full = (1 << len(adj)) - 1
    def extend(v, avail, left):
        nxt = avail & adj[v]
        if left == 1:
            return nxt.bit_count()
        return sum(extend(w, avail & ~adj[v], left-1) for w in verts(nxt))
    return sum(extend(v, full ^ (1 << v), k-1) for v in range(len(adj))) // 2

def make(m, deleted, labels, split):
    # Q = disjointness graph on the remaining pairs. D is a clique:
    # each label guard sees its star in Q; two blank guards see none.
    Q = [p for p in combinations(range(m), 2) if p not in deleted]
    q = len(Q)
    D = [None, None] + list(labels)
    side = [0, 1] + [int(i in split) for i in labels]
    A = [q+i for i,s in enumerate(side) if not s]
    B = [q+i for i,s in enumerate(side) if s]
    adj = [0]*(q+len(D))
    for x,y in combinations(range(len(adj)), 2):
        if y < q:
            edge = not set(Q[x]).intersection(Q[y])
        elif x < q:
            edge = D[y-q] in Q[x]
        else:
            edge = True
        if edge:
            adj[x] |= 1 << y
            adj[y] |= 1 << x
    assert all(any(adj[x] >> d & 1 for d in A+B) for x in range(q))
    return adj, q, A, B

def game(adj, A=None, B=None):
    n = len(adj)
    assert n <= 63
    full = (1 << n)-1
    closed = [x | 1 << i for i,x in enumerate(adj)]
    moves = [list(verts(x)) for x in closed]
    H = np.array(closed, dtype=np.uint64)
    safe = np.uint64(full) ^ (H[:,None,None] | H[None,:,None] | H[None,None,:])
    legal = np.ones(safe.shape, dtype=bool)
    if A is not None:
        for side in (A,B):
            s = np.array([v in side for v in range(n)])
            legal &= s[:,None,None] | s[None,:,None] | s[None,None,:]
    X = np.where(legal, safe, np.uint64(0))
    reps = np.array([p for p in combinations_with_replacement(range(n),3)
                     if legal[p]], dtype=np.intp).T
    def stats(x):
        masks = x[tuple(reps)]
        return sum(int(z).bit_count() for z in masks), int(np.count_nonzero(masks))
    hist = [stats(X)]
    while True:
        reply = np.zeros_like(X)
        for v in range(n):
            reply |= np.where(X & H[v], np.uint64(1 << v), np.uint64(0))
        reply[~legal] = full
        # Intersect over all jointly legal moves, without fixing which
        # physical cop supplies which side guard on the next turn.
        for axis in range(3):
            old = reply.swapaxes(0,axis)
            new = np.empty_like(old)
            for i,ix in enumerate(moves):
                new[i] = np.bitwise_and.reduce(old[ix], axis=0)
            reply = new.swapaxes(0,axis)
        Y = X & reply
        if np.array_equal(X,Y):
            return len(reps[0]), hist
        X = Y
        hist.append(stats(X))

for m in (5,6,7,8):
    for drop in (False,True):
        deleted = {(i,i+1) for i in range(0,m-1,2)} if drop else set()
        for split in (set(),set(range(m//2))):
            adj,q,A,B = make(m,deleted,range(m),split)
            p6 = paths(adj,6)
            print("labels,matching_deleted,star_side_sizes,Q_size,n,P6",
                  m,drop,(len(A)-1,len(B)-1),q,len(adj),p6,flush=True)
            if p6:
                continue
            openings,hist = game(adj,A,B)
            print("restricted (safe states,covered openings) by round",openings,hist,flush=True)
            if hist[-1][1] == openings:
                print("unrestricted", game(adj), "P5", paths(adj,5),flush=True)
```
