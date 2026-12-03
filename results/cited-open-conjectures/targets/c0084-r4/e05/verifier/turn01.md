```python
from collections import deque
from math import gcd

# Store 2*g for each orthogonal matrix g. Check every division is exact.
I = tuple(tuple(2 * int(i == j) for j in range(4)) for i in range(4))

def exact(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q

def mul(g, h):
    cols = tuple(zip(*h))
    return tuple(tuple(exact(sum(a*b for a, b in zip(row, col)), 2)
                       for col in cols) for row in g)

def reflection(n):
    k = sum(a*a for a in n)
    return tuple(tuple(I[i][j] - exact(4*n[i]*n[j], k)
                       for j in range(4)) for i in range(4))

S = dict(zip("ABCD", map(reflection, [(0,1,-1,0), (0,0,1,-1),
                                      (0,0,0,1), (1,-1,-1,-1)])))

def signed_rows(indices):
    return tuple(tuple((1 if k > 0 else -1)*a for a in I[abs(k)-1])
                 for k in indices)

x = signed_rows((-3,-4,1,2))
z = signed_rows((-3,-2,1,-4))
w = mul(signed_rows((-1,-2,-3,-4)), mul(S["A"], S["D"]))

# BFS gives a shortest simple-generator word for each element.
word, right, queue = {I: ""}, {}, deque([I])
while queue:
    g = queue.popleft()
    for c, s in S.items():
        h = right[g,c] = mul(g, s)
        if h not in word:
            word[h] = word[g] + c
            queue.append(h)

# Generate T by conjugation, without assuming the claimed list of normals.
T = set(S.values())
queue = deque(T)
while queue:
    t = queue.popleft()
    for s in S.values():
        u = mul(s, mul(t, s))
        if u not in T:
            T.add(u)
            queue.append(u)

def normal(t):
    col = next(v for v in zip(*(tuple(a-b for a,b in zip(i,j))
                                 for i,j in zip(I,t))) if any(v))
    k = gcd(*col) * (1 if next(a for a in col if a) > 0 else -1)
    n = tuple(a//k for a in col)
    assert reflection(n) == t
    return n

# Enumerate reduced subwords, retaining one embedding per endpoint.
def lower(reduced):
    pos = {I: ()}
    for i, c in enumerate(reduced, 1):
        for g, picks in list(pos.items()):
            h = right[g,c]
            if h not in pos and len(word[h]) == len(picks)+1:
                pos[h] = picks + (i,)
    return pos

Iw = lower(word[w])
J, queue = {I}, deque([I])
while queue:
    g = queue.popleft()
    for c in "BC":
        h = right[g,c]
        if h not in J:
            J.add(h)
            queue.append(h)

def maximal(g):
    return all(h == I or len(word[mul(g,h)]) < len(word[g]) for h in J)

def missing(g):
    return sorted(normal(t) for t in T if mul(t,g) not in Iw)

print("|W|, |W_J|, |T|, |I_w|:", len(word), len(J), len(T), len(Iw))
for label, g in [('x',x), ('z',z), ('w',w)]:
    miss = missing(g)
    print(label, "word/length:", word[g], len(word[g]), "in I_w:", g in Iw,
          "in M_J:", maximal(g), "degree:", len(T)-len(miss), "missing:", miss)

if z in Iw:
    zp = Iw[z]
    zw = ''.join(word[w][i-1] for i in zp)
    xp = lower(zw).get(x)
    print("z positions in w:", zp, "x positions within this z word:", xp)

eligible = []
for t in T:
    y = mul(t,x)
    if y in Iw and y != x and maximal(y) and x in lower(word[y]):
        miss = missing(y)
        eligible.append((normal(t), len(word[y]), len(T)-len(miss), miss))
print("Exhaustive eligible list (left normal, length, degree, missing normals):")
for row in sorted(eligible):
    print(row)
```
