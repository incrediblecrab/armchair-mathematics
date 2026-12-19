```python
from collections import Counter

L = 30
S = "abc"

def right(g):
    p,q,r,d,i,j = g
    return ((-p,q,-r,d,i+p,j+r), (q,p,d,r,i,j), (p,-q,r,-d,i,j))

def ids(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

E = [(1,0,0,1,0,0)]
idx = {E[0]: 0}
word = [""]
parent = [None]
for u,g in enumerate(E):
    if len(word[u]) < L:
        for s,h in enumerate(right(g)):
            if h not in idx:
                idx[h] = len(E)
                E.append(h)
                word.append(word[u]+S[s])
                parent.append((u,s))

n = len(E)
R = [[idx.get(h,-1) for h in right(g)] for g in E]
length = list(map(len,word))
bit = [1 << u for u in range(n)]
rank = [0]*(L+1)
I = [1]*n
above = [0]*n
for y in range(n):
    rank[length[y]] |= bit[y]
    if y:
        v,s = parent[y]
        m = I[v]
        for u in ids(I[v]):
            assert R[u][s] >= 0
            m |= bit[R[u][s]]
        I[y] = m
    for u in ids(I[y]):
        above[u] |= bit[y]

M = max(max(abs(g[4]),abs(g[5])) for g in E)
adj = [0]*n
for u,(p,q,r,d,i,j) in enumerate(E):
    for k in range(-2*M,2*M+1):
        for h in ((-p,-q,r,d,k-i,j), (p,q,-r,-d,i,k-j),
                  (r,d,p,q,j+k,i-k), (-r,-d,-p,-q,k-j,k-i)):
            y = idx.get(h)
            if y is not None:
                adj[u] |= bit[y]
up = [adj[u] & above[u] for u in range(n)]
for u in range(n):
    assert (adj[u] & I[u]).bit_count() == length[u]
    assert adj[u] == (up[u] | (adj[u] & I[u]))

pos = []
for w in range(n):
    pos.append(sum(bit[u] for u in ids(I[w]) if (adj[u]&I[w]).bit_count() > length[w]))

C = {k:Counter() for k in range(5,9)}
hist = {k:Counter() for k in C}
sample = {}
for w in range(1,n):
    desc = [s for s,v in enumerate(R[w]) if v >= 0 and length[v] < length[w]]
    if len(desc) != 1:
        continue
    s, = desc
    v = R[w][s]
    new = I[w] & ~I[v]
    for k,c in C.items():
        if length[w] < k:
            continue
        for x in ids(I[v] & ~pos[v] & rank[length[w]-k]):
            old = up[x] & pos[v]
            if not old:
                continue
            c["old_detector_starts"] += 1
            old_lost = old & ~pos[w]
            c["some_old_lost_before_Bx_filter"] += bool(old_lost)
            if (adj[x] & new).bit_count() != 1:
                continue
            assert not (pos[w] & bit[x])
            c["Bx1"] += 1
            final = up[x] & pos[w]
            extra = final & ~old
            c["positive_anywhere_above"] += bool(above[x] & pos[w])
            c["positive_non_neighbor_above"] += bool(above[x] & pos[w] & ~up[x])
            c["all_old_lost"] += not (final & old)
            c["some_old_lost"] += bool(old_lost)
            c["additional_detector"] += bool(extra)
            c["additional_from_old_regular"] += bool(extra & I[v])
            c["additional_from_new"] += bool(extra & new)
            for u in ids(old):
                qv = (adj[u] & I[v]).bit_count() - length[v]
                Bu = (adj[u] & new).bit_count()
                outside = not (bit[R[u][s]] & I[v])
                assert not outside or Bu >= 1
                hist[k][qv,Bu,outside] += 1
            sample.setdefault("first selected",(w,v,s,x))
            if extra:
                sample.setdefault("first with additional detector",(w,v,s,x))
            if old_lost:
                sample.setdefault("first with erasure",(w,v,s,x))

cols = ("old_detector_starts","some_old_lost_before_Bx_filter","Bx1",
        "positive_anywhere_above","positive_non_neighbor_above","all_old_lost",
        "some_old_lost","additional_detector","additional_from_old_regular",
        "additional_from_new")
print("corank",*cols)
for k,c in C.items():
    print(k,*(c[h] for h in cols))
print("old detector incidences: (old defect, new-neighbor count, us outside I_v)")
for k,h in hist.items():
    print(k,sorted(h.items()))
for key,(w,v,s,x) in sample.items():
    print(key,"v,s,w,x:",word[v],S[s],word[w],word[x] or "e")
    print("word length old_degree B final_degree")
    for u in (x,*ids(up[x] & I[w])):
        dv = (adj[u]&I[v]).bit_count() if bit[u]&I[v] else None
        dw = (adj[u]&I[w]).bit_count()
        print(word[u] or "e",length[u],dv,None if dv is None else dw-dv,dw)
```
