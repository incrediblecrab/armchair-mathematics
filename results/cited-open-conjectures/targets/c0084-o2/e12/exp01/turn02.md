```python
from collections import Counter, defaultdict
from itertools import combinations

e = (1, 2, 3)
S = dict(a=(2, 1, 3), b=(1, 3, 2), c=(1, 2, -3))

def mul(p, t):
    return tuple((1 if j > 0 else -1) * p[abs(j)-1] for j in t)

W, word = [e], {e: ""}
for p in W:
    for h, g in S.items():
        v = mul(p, g)
        if v not in word:
            W.append(v)
            word[v] = word[p] + h

def val(text):
    p = e
    for h in text:
        p = mul(p, S[h])
    return p

def subwords(text):
    I = {e}
    for h in text:
        I |= {mul(v, S[h]) for v in I}
    return I

def show(v):
    return word[v] or "e"

I = {v: subwords(word[v]) for v in W}
T = {mul(mul(p, g), val(word[p][::-1])) for p in W for g in S.values()}
F = {v: {mul(t, v) for t in T} for v in W}
q = {b: {v: len(F[v] & I[b]) - len(word[b]) for v in I[b]} for b in W}
A, u = val("bcabcab"), val("bcab")
assert len(W) == 48 and len(T) == 9 and q[A][u] == 1

minima = defaultdict(Counter)
stars = []
for B in W:
    L = 8 + len(word[B])
    fact = defaultdict(list)
    for p in I[A]:
        for t in I[B]:
            fact[mul(p, t)].append((p, t))
    K = set(fact)
    d = {v: len(F[v] & K) + len(fact[v]) for v in K}
    protected = defaultdict(set)
    for r in I[B]:
        for x in {mul(p, t) for p in I[u] for t in I[r]} - {mul(u, r)}:
            protected[x].add(r)
    minima[len(word[B])][min(d[x] - L for x in protected)] += 1
    for x, rs in protected.items():
        if d[x] != L:
            continue
        upK = {v for v in F[x] & K if len(word[v]) > len(word[x])}
        posK = sorted((word[v], d[v]) for v in upK if d[v] > L)
        sstar = sorted((word[p]+"s"+word[t], L+q[A][p]+q[B][t]) for p,t in fact[x])
        assert all(dy == L for _,dy in sstar) and len(posK) == 2
        print("B,x =", show(B), show(x), "r =", sorted(map(show,rs)),
              "positive K neighbors =", posK)
        if B != e:
            r = max(rs, key=lambda v: (len(word[v]),word[v]))
            zword = "bcabs" + word[r]
            positions = next(idx for idx in combinations(range(len(zword)), len(word[x]))
                             if "s" not in (sub := "".join(zword[i] for i in idx))
                             and val(sub) == x)
            stars.append((len(word[r]), len(word[x]), dict(
                B=show(B), x=show(x), w="bcabcabs"+word[B], z=zword,
                x_in_z=tuple(i+1 for i in positions), dw_x=d[x], dw_z=L+1+q[B][r],
                all_upward=sorted([(word[v], d[v]) for v in upK]+sstar))))
print("length(B): histogram of minimum eligible source defect across tops")
for n,h in sorted(minima.items()):
    print(n, sorted(h.items()))
if stars:
    print("nontrivial protected star:", max(stars,key=lambda a:a[:2])[2])
```
