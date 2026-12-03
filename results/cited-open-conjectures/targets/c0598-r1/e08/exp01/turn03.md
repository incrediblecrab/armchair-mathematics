```python
from itertools import product
from collections import Counter
import numpy as np

V = range(50)
ALL = (1 << 50) - 1
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def P(i,j): return 5*(i%5) + j%5
def Q(k,l): return 25 + 5*(k%5) + l%5
def coord(v):
    side,r = divmod(v,25)
    i,j = divmod(r,5)
    return side,i,j
def original_edge(u,v):
    a,i,j = coord(u)
    b,k,l = coord(v)
    if a==b:
        return i==k and (j-l)%5 in ((1,4) if not a else (2,3))
    return (l-j-i*k if not a else j-l-i*k)%5==0

H = [sum(1<<w for w in V if original_edge(v,w)) for v in V]
def completion(S):
    mask = sum(1<<s for s in S)
    return [sum(1<<w for w in V if w!=v and
                ((H[v]>>w)&1 or H[v]&H[w]&mask)) for v in V]

O = [(0,5,14,17,24),(1,6,10,18,20),(2,7,11,19,21),(3,8,12,15,22),
     (4,9,13,16,23),(25,31,38,41,45),(26,32,39,42,46),(27,33,35,43,47),
     (28,34,36,44,48),(29,30,37,40,49)]
def shift(v,h):
    side,i,j = coord(v)
    return (P,Q)[side](i,j+h)
for h in range(5):
    assert all(original_edge(shift(v,h),shift(w,h))==original_edge(v,w)
               for v in V for w in V)

def path_counts(A):
    counts = [0]*9
    def visit(v,free,d):
        counts[d] += 1
        if d<8:
            nxt = free & ~(A[v]|(1<<v))
            for w in bits(A[v]&free):
                visit(w,nxt,d+1)
    for v in V:
        visit(v,ALL^(1<<v),1)
    assert all(x%2==0 for x in counts[2:])
    return [counts[1]]+[x//2 for x in counts[2:]]

def exact_game(A,t):
    B = [a|(1<<i) for i,a in enumerate(A)]
    moves = [list(bits(b)) for b in B]
    block = np.zeros((7,256),dtype=np.uint64)
    for j in range(7):
        for m in range(1,256):
            z = m&-m
            v = 8*j+z.bit_length()-1
            block[j,m] = block[j,m^z] | np.uint64(B[v] if v<50 else 0)

    shape = (50,)*t
    grids = np.ogrid[tuple(slice(0,50) for _ in range(t))]
    canonical = np.ones(shape,dtype=bool)
    S = np.full(shape,ALL,dtype=np.uint64)
    for i,axis in enumerate(grids):
        S &= ~np.asarray(B,dtype=np.uint64)[axis]
        if i: canonical &= grids[i-1]<=axis
    pop = np.array([m.bit_count() for m in range(256)],dtype=np.uint8)
    trace = []
    first_empty = None
    while True:
        rows = np.ascontiguousarray(S[canonical])
        cells = pop[rows.view(np.uint8).reshape(-1,8)].sum(axis=1)
        trace.append((int(cells.sum()),int(np.count_nonzero(cells)),
                      int(cells.min()),int(cells.max())))
        if first_empty is None and cells.min()==0:
            C = tuple(map(int,np.unravel_index(np.argmax(canonical & (S==0)),shape)))
            first_empty = (len(trace)-1,C)
        if not cells.max():
            break
        # Legal robber replies, including a pass, then universal
        # quantification over independent moves of each labeled cop.
        X = np.zeros_like(S)
        for j in range(7):
            X |= block[j,(S>>np.uint64(8*j))&np.uint64(255)]
        for axis in range(t):
            Y = np.moveaxis(X,axis,0)
            Z = np.empty_like(Y)
            for v in V:
                Z[v] = np.bitwise_and.reduce(Y[moves[v]],axis=0)
            X = np.moveaxis(Z,0,axis)
        U = S&X
        if np.array_equal(U,S):
            break
        S = U
    win = trace[-1][1]==0
    assert win or trace[-1][2]>0
    print(" cops",t,"trace (safe states, nonempty multiset rows, min row, max row)",
          trace,"first empty (round, placement)",first_empty,flush=True)
    return win

# These are the only P8-free normalizer types not already dominated by <=2.
for mask in (52,240):
    S = sorted(v for i in bits(mask) for v in O[i])
    translates = {tuple(sorted(shift(v,h) for v in S)) for h in range(5)}
    assert len(translates)==5
    A = completion(S)
    print("mask",mask,"S",S,"translation multiplicity",len(translates),
          "edges",sum(a.bit_count() for a in A)//2,flush=True)
    counts = path_counts(A)
    print("unoriented induced paths, orders 1..8",counts,flush=True)
    assert counts[-1]==0
    for t in range(1,5):
        if exact_game(A,t):
            print("exact cop number",t,flush=True)
            break
    else:
        print("certified c=5 by preceding dominating five-set",flush=True)
```
