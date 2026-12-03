```python
from collections import Counter

B = 32
S = "abc"
e = (1, 0, 0, 1, 0, 0)

def left(g, s):
    A, B, C, D, U, V = g
    if s == "a": return -A, -B, C, D, 2-U, V
    if s == "b": return C, D, A, B, V, U
    return A, B, -C, -D, U, -V

def right(g, s):
    A, B, C, D, U, V = g
    if s == "a": return -A, B, -C, D, U+2*A, V+2*C
    if s == "b": return B, A, D, C, U, V
    return A, -B, C, -D, U, V

G, idx, word, parent = [e], {e: 0}, [""], [None]
for i, g in enumerate(G):
    if len(word[i]) == B: continue
    for s in S:
        h = left(g, s)
        if h not in idx:
            idx[h] = len(G)
            G.append(h)
            word.append(s + word[i])
            parent.append((s, i))

L = list(map(len, word))
step = {s: [idx.get(left(g, s), -1) for g in G] for s in S}
I, down = [{0}], [set()]
up = [[] for _ in G]
for i in range(1, len(G)):
    s, j = parent[i]
    I.append(I[j] | {step[s][k] for k in I[j]})
    # All one-letter deletions, without requiring the resulting word to be reduced.
    down.append({j} | {step[s][k] for k in down[j]})
    assert -1 not in I[i] and len(down[i]) == L[i] and down[i] <= I[i]
    for k in down[i]:
        up[k].append(i)

def desc(i):
    return "".join(s for s in S if (j := idx.get(right(G[i], s))) is not None and L[j] < L[i])

D = list(map(desc, range(len(G))))
M = [i for i in range(len(G)) if "a" in D[i] and "c" in D[i]]
def point(g):
    A, B, C, D, U, V = g
    return A+U, C+V

P = list(map(point, G))
assert len({P[i] for i in M}) == len(M)

# Mirror labels store the actual RHS: "+",4 means u+v=4, not u+v=8.
def mirror(p, q):
    u,v = p
    r,s = q
    assert p != q
    if v == s and (u+r)%2 == 0: return "u", (u+r)//2
    if u == r and (v+s)%2 == 0: return "v", (v+s)//2
    if r-u == s-v and (r+v)%2 == 0: return "+", r+v
    if r-u == v-s and (r-v)%2 == 0: return "-", r-v

def reflect(g, m):
    A,B,C,D,U,V = g
    f,k = m
    if f == "u": return -A,-B,C,D,2*k-U,V
    if f == "v": return A,B,-C,-D,U,2*k-V
    if f == "+": return -C,-D,-A,-B,k-V,k-U
    return C,D,A,B,V+k,U-k

edges = {}
for x in M:
    E = []
    for y in M:
        if y == x: continue
        m = mirror(P[x], P[y])
        if m is None: continue
        h = idx[reflect(G[x], m)]
        assert P[h] == P[y] and ((h in up[x]) if L[h]>L[x] else (h in down[x]))
        E.append((m,y,h))
    edges[x] = E

stats, axis_hist, survivor_hist, samples = Counter(), Counter(), Counter(), {}
def capture(key, w, x, z, eligible, positive):
    score = (L[w], len(eligible), L[x], word[w], word[x])
    if key in samples and samples[key][0] <= score: return
    def vertex(i): return (word[i], P[i], L[i], D[i], deg[P[i]])
    samples[key] = (score, {
        "w":vertex(w), "x":vertex(x), "witness":vertex(z),
        "interval_size":len(I[w]), "cosets":len(maxima),
        "eligible_upward_(mirror,word,point,length,descents,degree)":
            [(m,*vertex(h)) for m,y,h in eligible],
        "all_positive_upward_(mirror,word,point,length,descents,degree)":
            [(m,*vertex(h)) for m,y,h in positive],
    })

for w in M:
    stats["tops"] += 1
    maxima = set(M) & I[w]
    assert len(I[w]) == 4*len(maxima)
    E = {x:[edge for edge in edges[x] if edge[1] in maxima] for x in maxima}
    deg = {P[x]:2+len(E[x]) for x in maxima}
    # Independent degree calculation on actual elements, not the quotient.
    for h in I[w]:
        assert deg[P[h]] == L[h] + sum(k in I[w] for k in up[h])
    positives = [z for z in maxima if deg[P[z]] > L[w]]
    assert min(deg.values()) == L[w]
    below_positive = set().union(*(I[z] for z in positives))
    for x in maxima:
        stats["comparable_max_pairs"] += 1
        if deg[P[x]] != L[w]: continue
        stats["zero_pairs"] += 1
        upward = [(m,y,h) for m,y,h in E[x] if L[h] > L[x]]
        assert len(upward) == L[w]-L[x]
        eligible = [(m,y,h) for m,y,h in upward if h == y]
        positive = [(m,y,h) for m,y,h in upward if deg[P[y]] > L[w]]
        if x not in below_positive:
            assert not positive
            continue
        stats["zero_with_positive_above"] += 1
        z = next(z for z in positives if x in I[z])
        pd = [(m,y,h) for m,y,h in positive if m[0] in "+-"]
        pa = [(m,y,h) for m,y,h in positive if m[0] in "uv"]
        ed = sum(y==h for m,y,h in pd)
        ea = sum(y==h for m,y,h in pa)
        survivor_hist[ea+ed] += 1
        if pd: stats["has_positive_diagonal"] += 1
        if len(pd)>ed: stats["loses_some_positive_diagonal"] += 1
        if len(pa)>ea: stats["loses_some_positive_axis"] += 1
        if pd and ed==0:
            stats["loses_all_positive_diagonals"] += 1
            axis_hist[ea] += 1
            capture("all_positive_diagonals_lost", w,x,pd[0][2],eligible,positive)
        if len(pd)>ed:
            capture("lost_positive_diagonal", w,x,next(h for m,y,h in pd if h!=y),eligible,positive)
        if ea+ed == 0:
            stats["counterexamples"] += 1
            capture("counterexample", w,x,positive[0][2] if positive else z,eligible,positive)
        if ea+ed == 1:
            capture("unique_survivor", w,x,z,eligible,positive)

print("length_bound", B, "elements", len(G))
print("counts", sorted(stats.items()), "counterexamples", stats["counterexamples"])
print("positive eligible axis count when every positive diagonal loses J", sorted(axis_hist.items()))
print("total positive eligible count on zero-with-positivity-above pairs", sorted(survivor_hist.items()))
for key, (_, record) in samples.items():
    print(key, record)
```
