```python
from collections import Counter
from itertools import product
import numpy as np

def edges(f):
    a, b, c = f
    return ((a, b), (b, c), (c, a))

def block(word):
    # 0=A, 1=B, 2=h=s_0, 2+j=s_j, s_k=r. X is the common
    # four-spoke geometry of the two length-two diagonal choices.
    k = len(word)
    color = [1, 2, 0] + [None] * k
    faces = []
    for j, tile in enumerate(word):
        s, t = 2+j, 3+j
        if tile == "H":  # direct pole edge
            faces += [(0,s,1), (0,1,t)]
            color[t] = color[s]
        elif tile == "V":  # direct seam edge
            faces += [(0,s,t), (s,1,t)]
            color[t] = 3-color[s]
        else:
            x = len(color)
            faces += [(0,s,x), (s,1,x), (1,t,x), (t,0,x)]
            color[t] = color[s]
            color.append(3-color[s])

    incid = Counter(tuple(sorted(e)) for f in faces for e in edges(f))
    assert set(e for e, v in incid.items() if v == 1) == {
        (0,2), (1,2), (0,2+k), (1,2+k)}
    assert max(incid.values()) == 2 and len(color)-len(incid)+len(faces) == 1
    adj = [set() for _ in color]
    for a,b in incid:
        adj[a].add(b)
        adj[b].add(a)
    assert all(len({color[v] for v in f}) == 3 for f in faces)
    return faces, adj, color

def bits(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

def equal_pole_queries(faces, adj, hub):
    # Poles both 0; hub=0,1 exhausts its possible relation to them.
    n = len(adj)
    rows = 4**(n-3)
    idx = np.arange(rows, dtype=np.uint32)
    c = np.zeros((n, rows), dtype=np.uint8)
    c[2] = hub
    for v in range(3,n):
        c[v] = (idx >> (2*(v-3))) & 3
    rainbow = [bits((c[a]!=c[b]) & (c[a]!=c[d]) & (c[b]!=c[d]))
               for a,b,d in faces]
    pop = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)
    private = []
    for v in range(3,n):
        seen = np.bitwise_or.reduce(1 << c[sorted(adj[v])], axis=0)
        incident = sum(1 << j for j,f in enumerate(faces) if v in f)
        private.append((incident, bits(pop[seen] >= min(3,len(adj[v])))))
    # A marked face must be rainbow. Choosing its missing color for the
    # tip satisfies the tip and all three corners simultaneously.
    allowed = [(1 << rows)-1]
    result = []
    for m in range(1 << len(faces)):
        if m:
            b = m & -m
            allowed.append(allowed[m^b] & rainbow[b.bit_length()-1])
        q = allowed[m]
        for incident, good in private:
            if not (m & incident):
                q &= good
        result.append(bool(q))
    return result

freq, formal = Counter(), Counter()
sizes, eqclasses, eqexample = Counter(), Counter(), {}
for k in (2,3):
    for w in product("HVX", repeat=k):
        if w.count("H") > 1:
            continue
        word = "".join(w)
        faces, base, core = block(word)
        eq0, eq1 = [equal_pole_queries(faces, base, h) for h in (0,1)]
        for m in range(1 << len(faces)):
            adj = [a.copy() for a in base]
            color = core.copy()
            for j,f in enumerate(faces):
                if (m >> j) & 1:
                    tip = len(color)
                    color.append(6-sum(color[v] for v in f))
                    adj.append(set(f))
                    for v in f:
                        adj[v].add(tip)
            masks = [sum(1 << z for z in {color[u] for u in a}) for a in adj]
            assert all(not (s & (1 << z)) for s,z in zip(masks,color))
            assert all(masks[v].bit_count() >= min(3,len(adj[v]))
                       for v in range(3,len(adj)))
            # The three masks come from ONE assignment, including its tips.
            sig = (masks[2],masks[0],masks[1])  # h,A,B
            freq[sig] += 1
            formal[sig] += 2**w.count("X")
            sizes[k] += 1
            key = (k,eq0[m],eq1[m])
            eqclasses[key] += 1
            eqexample.setdefault(key, (word,m))

def rotate(mask, i):
    return (mask & 1) | sum(1 << (1+(c-1+i)%3)
                             for c in (1,2,3) if mask & (1 << c))

rot = [{s: tuple(rotate(v,i) for v in s) for s in freq} for i in range(3)]

def join(a,b,c):
    x,y,z = rot[0][a],rot[1][b],rot[2][c]
    # Named global colors: h=0, poles=(1,2,3). Each shared vertex
    # already has at least three distinct neighbors in the skeleton.
    return (x[0]|y[0]|z[0], x[1]|z[2], y[1]|x[2], z[1]|y[2])

repeated = sum(n for s,n in freq.items()
               if all(m.bit_count() >= 3 for m in join(s,s,s)))
good = labeled_good = bad = 0
for a,b,c in product(freq, repeat=3):
    count = freq[a]*freq[b]*freq[c]
    if all(m.bit_count() >= 3 for m in join(a,b,c)):
        good += count
        labeled_good += formal[a]*formal[b]*formal[c]
    else:
        bad += count
        print("failed witness signatures", a,b,c, flush=True)

print("geometric marked words by length:", sorted(sizes.items()))
print("witness signatures (h,A,B) and frequencies:", sorted(freq.items()))
print("equal poles, checking all private vertices incl r, no shared demands:")
for (k,same,diff),n in sorted(eqclasses.items()):
    print(" k, feasible hub=same, feasible hub=different, count, first (word,face bits):",
          k,same,diff,n,eqexample[k,same,diff])
print("repeated marked words certified:", repeated, "/", sum(freq.values()))
print("ordered triples certified, failed witness:", good,bad)
print("counting the two length-two diagonal labels separately:",
      labeled_good, "/", sum(formal.values())**3)
```
