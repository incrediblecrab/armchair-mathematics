```python
from math import comb
from itertools import product

# Independent upper bound: choose each next factor to maximize the length
# of its trace on the current colon. For every remaining factor, that trace
# can only shrink after another colon, so the three chosen lengths decrease
# weakly. This argument also applies when two factor labels represent one form.
c = (1, 3, 6, 9, 10, 9, 6, 3, 1)  # CI(1,3,4,4)
def mac(n, i):
    s = 0
    for k in range(i, 0, -1):
        if n == 0:
            break
        t = k
        while comb(t+1, k) <= n:
            t += 1
        n -= comb(t, k)
        s += comb(t+1, k+1)
    return s

def ok_edge(i, a, b):
    if i == 0:
        return b <= 3*a
    return b <= mac(a, i) - int(i >= 3 and a > 0)

def gen(q=(), length=0):
    i = len(q)
    if i == len(c):
        yield q
        return
    for b in range(min(c[i], 43-length)+1):
        if i and not ok_edge(i-1, q[-1], b):
            continue
        # The edge 8-i --> 9-i of the linked residual is now known.
        if i and not ok_edge(8-i, c[i]-b, c[i-1]-q[-1]):
            continue
        yield from gen(q+(b,), length+b)

best = [{} for _ in range(3)]
counts = [0]*3
for q in gen():
    for k in range(3):
        if any(q[8-k:]):
            continue
        counts[k] += 1
        n, tail = sum(q), q[6-k]+q[7-k]
        if n not in best[k] or tail > best[k][n][0]:
            best[k][n] = tail, q

triples = []
for a in best[0]:
    for b in best[1]:
        d = 43-a-b
        if a >= b >= d and d in best[2]:
            triple = (a,b,d)
            tails = tuple(best[k][n][0] for k,n in enumerate(triple))
            triples.append((sum(tails), triple, tails))
print("one-factor profile counts by position:", counts)
print("sorted length triples:", len(triples))
M = max(z[0] for z in triples)
print("upper bound using only sorted trace lengths:", M)
print("maximizing triples and contributions:",
      [(t,s) for m,t,s in triples if m == M])

# Boundary example, not a counterexample. Set x=0 in k[x,y,z,w] and
# start with the monomial box y^3=z^4=w^4=0. Remove five upper monomials,
# the reflections of the divisor-closed set {1,z,z^2,z^3,y}.
box = set(product(range(3),range(4),range(4)))
small = {(0,i,0) for i in range(4)} | {(1,0,0)}
D = box - {(2-i,3-j,3-k) for i,j,k in small}
assert all(tuple(e[i]-(i==t) for i in range(3)) in D
           for e in D for t in range(3) if e[t])
h = tuple(sum(sum(e)==i for e in D) for i in range(9))
assert sum(h) == 43 and h[6]+h[7] == 6 and not any(h[8:])
print("explicit monomial quotient h:", h)
```
