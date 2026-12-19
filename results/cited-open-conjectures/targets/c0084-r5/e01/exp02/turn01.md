```python
from collections import Counter, deque
from functools import cache
from itertools import groupby

# Coordinates in the simple coroot basis: 1 is short, 2 is long, 0 is affine.
# (a,b,c,d,p,q) acts by (v,h) -> (av+bh+p, cv+dh+q).
E = (1, 0, 0, 1, 0, 0)
S = ((1, -1, 0, -1, 1, 2), (-1, 1, 0, 1, 0, 0), (1, 0, 3, -1, 0, 0))
J = (1, 2)

def mul(g, h):
    a,b,c,d,p,q = g
    A,B,C,D,P,Q = h
    return (a*A+b*C, a*B+b*D, c*A+d*C, c*B+d*D, a*P+b*Q+p, c*P+d*Q+q)

def inv(g):
    a,b,c,d,p,q = g
    k = a*d-b*c
    assert abs(k) == 1
    return (k*d, -k*b, -k*c, k*a, k*(b*q-d*p), k*(c*p-a*q))

@cache
def step(g, i):
    return mul(g, S[i])

def product(seq):
    g = E
    for i in seq:
        g = step(g, i)
    return g

word = {E: ()}
queue = deque([E])
while queue:
    g = queue.popleft()
    if len(word[g]) == 31:
        continue
    for i in range(3):
        h = step(g, i)
        if h not in word:
            word[h] = word[g] + (i,)
            queue.append(h)

L = {g: len(v) for g,v in word.items()}
X = (1,2,1,2,1,2)
x = product(X)
assert x == (-1,0,0,-1,0,0) and L[x] == 6

def text(v):
    return ''.join(map(str,v)) or 'e'

def key(g):
    return L[g], word[g]

def interval(seq):
    I = {E}
    for i in seq:
        I |= {step(g,i) for g in I}
    return I

@cache
def down(g):
    v = word[g]
    D = tuple(product(v[:i] + v[i+1:]) for i in range(len(v)))
    assert len(set(D)) == L[g] and all(L[h] < L[g] for h in D)
    return D

def maximal(g):
    return all(L[step(g,i)] < L[g] for i in J)

def above_x(g):
    # The only reduced words for x are the two finite alternating words of length 6.
    return sum(1 for _ in groupby(i for i in word[g] if i in J)) >= 6

def reflection(g):
    a,b,c,d,p,q = g
    return a*d-b*c == -1 and mul(g,g) == E

def on_dominant_ray(g):
    p,q = g[4:]  # g(0) = (g x^{-1})(0)
    return p > 0 and (q == 2*p or 2*q == 3*p)

lifts = sorted((g for g in word if L[g] <= 24 and
                all(L[step(g,i)] > L[g] for i in J)), key=key)
assert Counter(L[g] for g in lifts) == {k: 1+k//5 for k in range(25)}
stats, xdef, eligible_lengths = Counter(), Counter(), set()
zero_rows, hits = [], []
for u in lifts:
    w = mul(u,x)
    n = L[w]
    assert maximal(w) and n == L[u]+6
    left = tuple(i for i in J if L[mul(S[i],w)] < n)
    if left == J:
        stats['excluded_spherical'] += 1
        continue
    stats['tested'] += 1
    I = interval(word[u]+X)
    deg = dict.fromkeys(I,0)
    neighbors = []
    for g in I:
        D = down(g)
        deg[g] += len(D)
        for h in D:
            deg[h] += 1
        if x in D:
            neighbors.append(g)
    assert min(deg.values()) == n
    eligible = sorted((g for g in neighbors if maximal(g)), key=key)
    eligible_lengths.update(L[g]-6 for g in eligible)
    positive = sorted((g for g in I if above_x(g) and deg[g]>n), key=key)
    pos_nbr = sorted((g for g in neighbors if deg[g]>n), key=key)
    off = [g for g in pos_nbr if not on_dominant_ray(g)]

    # Independent neighbor test at x: y x^{-1} must be a genuine affine
    # reflection, not a glide reflection. No ray filter is used for eligibility.
    assert set(neighbors) == {g for g in I if L[g]>6 and reflection(mul(g,x))}
    assert all(above_x(g) for g in neighbors)
    xdef[deg[x]-n] += 1
    if deg[x] > n:
        stats['detected_at_x'] += 1
        continue
    row = (text(word[u]), n, [(L[g]-6,deg[g]) for g in eligible],
           len(positive), len(pos_nbr), len(off))
    zero_rows.append(row)
    if any(deg[g]>n for g in eligible):
        stats['detected_at_eligible_only_after_x'] += 1
    elif positive:
        stats['lookup_failures'] += 1
        stats['failures_with_positive_off_ray_neighbor'] += bool(off)
        hits.append((u,w,I,deg,eligible,off,pos_nbr,positive,left))
    else:
        stats['regular_above_x'] += 1

print("minimal lifts:", len(lifts), "outcomes:", dict(stats))
print("q_w(x) histogram:", sorted(xdef.items()))
print("observed eligible length differences:", sorted(eligible_lengths))
print("q_w(x)=0 rows: (u, length(w), [(length(y)-6, degree(y))], "
      "#positive in [x,w], #positive upward neighbors, #positive off-ray upward neighbors)")
for row in zero_rows:
    print(row)

if hits:
    u,w,I,deg,eligible,off,pos_nbr,positive,left = min(
        hits, key=lambda h: (not bool(h[5]),key(h[0])))
    z = (off or pos_nbr or positive)[0]
    print("CERTIFICATE: x =",text(X),"u =",text(word[u]),"w =",text(word[u]+X),
          "z =",text(word[z]),"length(w) =",L[w],"|I_w| =",len(I),"left descents in J =",left)
    print("role, reduced word, image of origin, length, down-degree, up-degree, full degree")
    for role,g in [('x',x), *(('eligible',y) for y in eligible), ('witness',z)]:
        gi = inv(g)
        direct = [h for h in I if reflection(mul(h,gi))]
        assert len(direct) == deg[g]
        print(role,text(word[g]),g[4:],L[g],sum(L[h]<L[g] for h in direct),
              sum(L[h]>L[g] for h in direct),deg[g])
    print("positions in z whose deletion gives x (1-based):",
          [i+1 for i,h in enumerate(down(z)) if h==x])
```
