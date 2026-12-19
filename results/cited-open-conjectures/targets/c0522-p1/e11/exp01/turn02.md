```python
from itertools import combinations
from collections import Counter
import numpy as np

V = range(24)
pairs = set(combinations(V, 2))
O = range(4)
B = range(5, 12)
def edge(a, b):
    return tuple(sorted((a, b)))

base = {(i, j) for i in range(5) for j in B if (i, j) != (4, 5)}

# Construction 1: retain the two ordinary edges, but raise the minimum
# H-codegree to two. Each B column chooses an edge of a 6-cycle plus chord
# in each of two outsider groups. Join the two H-cliques by a matching.
H2 = base | (set(combinations(O, 2)) - {(0, 1), (2, 3)})
for start in (12, 18):
    H2.update(combinations(range(start, start + 6), 2))
    for j, (s, t) in zip(B, [(i, (i+1) % 6) for i in range(6)] + [(2, 5)]):
        H2.update([(j, start+s), (j, start+t)])
    H2.add((4, start))
H2.update((12+i, 18+i) for i in range(6))

# Construction 2: require all six ordinary edges to be PRESENT.
# Rows 0,1 miss outsider pair P; rows 2,3 miss Q. Make P x Q complete
# in H. Five B columns, but not the other two, see all four in H.
P, Q = (12, 13), (14, 15)
H6 = base | {(i, j) for i in O for j in (P if i < 2 else Q)}
H6.update((i, j) for i in P for j in Q)
H6.update((i, j) for i in range(6, 11) for j in P+Q)

size = 1 << 24
pop = np.zeros(size, dtype=np.uint8)
for i in V:
    n = 1 << i
    pop[n:2*n] = 1 + pop[:n]
half = pop == 12
del pop

def evaluate(name, H):
    G = pairs - H
    hn = [set() for _ in V]
    for i, j in H:
        hn[i].add(j)
        hn[j].add(i)
    print(name, "G edges, min degree, min H-codegree, root H-codegree:",
          len(G), 23-max(map(len, hn)), min(len(hn[i]&hn[j]) for i,j in G),
          len(hn[4]&hn[5]), flush=True)
    # Highest-vertex matching recurrence modulo 65536. For every queried
    # subset (order <=12), its true count is <=11!!=10395, so this is exact.
    p = np.zeros(size, dtype=np.uint16)
    p[0] = 1
    for j in V:
        n = 1 << j
        for i in range(j):
            if (i, j) in G:
                shape = (-1, 2, 1 << i)
                p[n:2*n].reshape(shape)[:,1,:] += p[:n].reshape(shape)[:,0,:]
    rev = p[::-1]
    bad = half & (p == 0)
    fail = bad & (rev != 0)
    print("nonmatching halves, directed closure failures:", int(bad.sum()), int(fail.sum()))
    if fail.any():
        s = int(np.argmax(fail))
        print("first failure (S,p(S),p(comp)):", hex(s), int(p[s]), int(rev[s]))
    eligible = half & (p != 0) & (rev != 0)
    hist = Counter()
    pos = []
    for i, j in sorted(G):
        shape = (-1, 2, 1 << (j-i-1), 2, 1 << i)
        a = p.reshape(shape)
        hit = eligible.reshape(shape)[:,1,:,1,:] & (a[:,1,:,1,:] == a[:,0,:,0,:])
        cnt = int(np.count_nonzero(hit))
        hist[cnt] += 1
        if cnt:
            pos.append(((i,j), cnt))
    print("eligible forcing halves -> edge multiplicity:", sorted(hist.items()))
    print("edges with positive counts:", pos)
    for i,j in [(4,5)] + sorted(set(combinations(O,2)) & G):
        if name == "minimum-codegree two" or (i,j) == (4,5):
            s = 4095
        elif (i < 2) == (j < 2):
            s = sum(1 << v for v in (i,j,*B,*(P if i < 2 else Q),16))
        else:
            s = sum(1 << v for v in (i,j,*range(5,11),*P,*Q))
        print((i,j), "specified S, p, p_reduced, p_comp:",
              hex(s), int(p[s]), int(p[s ^ (1<<i) ^ (1<<j)]), int(rev[s]))

evaluate("minimum-codegree two", H2)
evaluate("six ordinary edges", H6)
```
