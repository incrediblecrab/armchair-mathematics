```python
from collections import Counter

# Fundamental alcove: 0 < y < x < 1/2. Store translation and two matrix columns.
def right(g, i):
    x, y, a, b, c, d = g
    if i == 0:
        return (x+a, y+b, -a, -b, c, d)
    if i == 1:
        return (x, y, c, d, a, b)
    return (x, y, a, b, -c, -d)

bound = 12
cap = 6*bound + 4
identity = (0, 0, 1, 0, 0, 1)
group, index = [identity], {identity: 0}
length, parent, last = [0], [-1], [-1]
for v, g in enumerate(group):
    if length[v] == cap:
        break
    for i in range(3):
        h = right(g, i)
        if h not in index:
            index[h] = len(group)
            group.append(h)
            length.append(length[v]+1)
            parent.append(v)
            last.append(i)

R = [tuple(index.get(right(g, i), -1) for i in range(3)) for g in group]
down, covers = [()], [()]
for v in range(1, len(group)):
    p, i = parent[v], last[v]
    # All single-letter deletions, including those leaving nonreduced words.
    ds = (p,) + tuple(R[h][i] for h in down[p])
    assert len(set(ds)) == length[v] and all(0 <= h < v for h in ds)
    down.append(ds)
    covers.append(tuple(h for h in ds if length[h]+1 == length[v]))

def word(v):
    out = []
    while v:
        out.append(last[v])
        v = parent[v]
    return out[::-1]

def predicted(A, B, u, v):
    S, H, s = A+B, A-B, u+v
    eps = (s-H) % 2
    K = max(0, u-B, s-2*B)
    M = max(2*(H+eps), H+eps+s, 2*u)
    return 2*(H-K) + 2*A-M

stats = Counter()
for A in range(bound+1):
    for B in range(A+1):
        # t_{-(A,B)} w_0, with w_0 = -Id for J={1,2}.
        w = index[-A, -B, -1, 0, 0, -1]
        L = length[w]
        assert L == 4*A+2*B+4
        I = {0}
        for i in word(w):
            I.update([R[h][i] for h in I])
        assert -1 not in I

        # Direct full-flag degrees, with no polygon or dominance assumption.
        degree = {h: length[h] for h in I}
        for h in I:
            for k in down[h]:
                degree[k] += 1
        assert min(degree.values()) >= L
        pos = {h for h in I if degree[h] > L}
        closure = pos.copy()
        for h in sorted(I, reverse=True):
            if h in closure:
                closure.update(covers[h])
        near = {k for h in pos for k in down[h]}
        hidden = [h for h in closure-pos-near
                  if all(length[R[h][i]] < length[h] for i in (1, 2))]
        if hidden:
            x = hidden[0]
            above = {x}
            for h in sorted(I):
                if any(k in above for k in covers[h]):
                    above.add(h)
            z = min(pos & above)
            nbr = sorted(h for h in I if x in down[h])
            print("WITNESS", (A,B), "w,x,z", word(w), word(x), word(z),
                  "length(w),d(x),d(z)", L, degree[x], degree[z],
                  "all upward images and degrees", [(word(h),degree[h]) for h in nbr])
            raise SystemExit

        P = {(x,y) for x in range(-A,A+1) for y in range(-A,A+1)
             if abs(x)+abs(y) <= A+B}
        assert Counter(group[h][:2] for h in I) == {p:8 for p in P}
        orbit_q = {}
        for h in I:
            u, v = sorted(map(abs, group[h][:2]), reverse=True)
            q = degree[h]-L
            assert q == predicted(A,B,u,v), ("degree", A,B,u,v,q)
            orbit_q[u,v] = q
        for (u,v), q in orbit_q.items():
            zero = (u+v >= A-1 if B == 0 else
                    u == A if A == B else u == A or u+v == A+B)
            assert (q == 0) == zero, ("zero set", A,B,u,v,q)

        stats.update(tops=1, full_pairs=len(I), coset_pairs=len(P),
                     dominant_pairs=len(orbit_q), zero_full=len(I)-len(pos),
                     zero_dominant=sum(q == 0 for q in orbit_q.values()),
                     zero_below_positive=len(closure-pos), hidden_maximal=len(hidden))
        if (A,B) in {(2,1),(3,0)}:
            print("top", (A,B), "full length", L, "dominant defects", sorted(orbit_q.items()))
print("A <=", bound, dict(stats))
```
