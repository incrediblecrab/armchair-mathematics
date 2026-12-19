```python
from collections import Counter

B = 32
p = (1, 0)
def sact(s, x):
    u, v = x
    return ((2-u, v), (v, u), (u, -v))[s]

# BFS on Wp gives the minimal representative of each coset.
# Its maximum is obtained by appending ac. Since ac fixes p,
# P_w for that maximum is already computed by the minimal word.
pts = [p]
word = {p: ""}
ideal = {p: frozenset([p])}
for x in pts:
    if len(word[x]) + 2 == B:
        continue
    for s, letter in enumerate("abc"):
        y = sact(s, x)
        if y in word:
            continue
        pts.append(y)
        word[y] = letter + word[x]
        ideal[y] = ideal[x].union(sact(s, t) for t in ideal[x])

def forms(x):
    u,v = x
    return (u,v,u+v,u-v)

def boxes(points):
    vs = list(map(forms, points))
    return tuple((min(c), max(c)) for c in zip(*vs)) if vs else ()

stats, jumps, topdef, best = Counter(), Counter(), Counter(), {}
def save(tag, candidate):
    if tag not in best or candidate < best[tag]:
        best[tag] = candidate

for w in pts:
    P = ideal[w]
    L = len(word[w])+2
    rows = Counter(y for x,y in P)
    cols = Counter(x for x,y in P)
    diag1 = Counter((x%2,x+y) for x,y in P)
    diag2 = Counter((x%2,x-y) for x,y in P)
    # Row and column counts each include x, canceling the +2 for its stabilizer.
    q = {(x,y): rows[y]+cols[x]+diag1[1-x%2,x+y]+diag2[1-x%2,x-y]-L
         for x,y in P}
    assert min(q.values()) == 0 and q[w] == 0
    stats["tops"] += 1
    stats["pairs"] += len(P)
    stats["zero"] += sum(d == 0 for d in q.values())
    topdef[max(q.values())] += 1
    for z in P:
        assert ideal[z] <= P
        if not q[z]:
            continue
        for x in ideal[z]:
            if q[x] >= q[z]:
                continue
            stats["strict_rise_triples"] += 1
            jumps[q[x],q[z]] += 1
            u,v = x
            r,t = z
            axis = u == r or v == t
            diagonal = u%2 != r%2 and abs(u-r) == abs(v-t)
            kind = "axis" if axis else "diagonal" if diagonal else "nonedge"
            stats["rise_"+kind] += 1
            save("first_rise_"+kind, (L, len(word[x]), word[w]+"ac", word[x]+"ac",
                                           word[z]+"ac", w, x, z, q[x]+L, q[z]+L))
    whole = boxes(P)
    split = [boxes(t for t in P if t[0]%2 == i) for i in range(2)]
    holes = [0,0]
    for u in range(whole[0][0], whole[0][1]+1):
        for v in range(whole[1][0], whole[1][1]+1):
            t = (u,v)
            if (u+v)%2 != 1 or t in P:
                continue
            f = forms(t)
            for i,b in enumerate((whole,split[u%2])):
                if b and all(lo <= d <= hi for d,(lo,hi) in zip(f,b)):
                    holes[i] += 1
                    save(("first_hole",i), (L,word[w]+"ac",w,t,b))
    for i in range(2):
        stats["tops_with_holes_"+str(i)] += int(holes[i]>0)

assert (stats["tops"], stats["pairs"], stats["zero"]) == (331,43543,8853)
print("independent point-orbit computation", dict(stats))
print("max defect in each lower interval : number of tops", sorted(topdef.items()))
print("defect increases (old,new):triple count; first 36",sorted(jumps.items())[:36])
print("examples", best)
for w in [(1,0),(0,1),(3,2),(4,1),(5,0),(5,2),(6,3),(7,4),(7,6),(-5,2),(2,-5),(0,-5)]:
    if w in ideal:
        print("top point, maximum length, |P|, bounds in (u,v,u+v,u-v) by parity:",w,
              len(word[w])+2,len(ideal[w]),
              [boxes(t for t in ideal[w] if t[0]%2 == i) for i in range(2)])
```
