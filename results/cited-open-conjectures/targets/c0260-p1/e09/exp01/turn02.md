```python
from itertools import combinations, permutations
from collections import Counter
from random import Random

# A connected H-R would need at least 40-|R| edges. Each selected join
# deletes four distinct H-edges, but the eight pentagons require >=16 joins.
print("Connectivity permits |R|:", [r for r in range(16, 42) if 82-4*r >= 40-r])

# Certify full six-colorability across cyclic orders, without requiring R.
# Seek three pentagons with different omitted columns and one consecutive
# column pair on each, partitioning 0..5 and never pairing 0 with 1.
pairs = list(combinations(range(6), 2))
idx = {p:i for i,p in enumerate(pairs)}
allowed = [(1 << i, (1 << a) | (1 << b)) for i,(a,b) in enumerate(pairs) if (a,b) != (0,1)]
bit_for = {v:k for k,v in allowed}
def pairmask(row):
    return sum(1 << idx[tuple(sorted((a,b)))] for a,b in zip(row,row[1:]+row[:1])
               if {a,b} != {0,1})

def cycles(i):
    row = [j for j in range(6) if j != i % 6]
    return [(row[0],)+tail for tail in permutations(row[1:]) if tail[0] < tail[-1]]

options = [cycles(i) for i in range(8)]
masks = [[pairmask(row) for row in group] for group in options]
assert all(len(group) == 12 for group in options)
unique = set(sum(masks, []))
finish = {}
for x in unique:
    for y in unique:
        z = 0
        for k,a in allowed:
            if k & x:
                for l,b in allowed:
                    if l & y and not a & b:
                        z |= bit_for.get(63 ^ (a|b), 0)
        finish[x,y] = z

bad = [()]
print("Uncovered prefixes by number of assigned pentagons (12 choices per row):")
K = None
for i in range(8):
    nxt = []
    for prefix in bad:
        ends = 0
        for a,b in combinations(range(i),2):
            if len({a%6, b%6, i%6}) == 3:
                ends |= finish[masks[a][prefix[a]], masks[b][prefix[b]]]
        nxt.extend(prefix+(k,) for k,x in enumerate(masks[i]) if not ends & x)
    print(i+1, len(nxt), "of", 12**(i+1), flush=True)
    bad = nxt
    if not bad:
        K = i+1
        break

def active_pairs(rows):
    for ids in combinations(range(K),3):
        if len({i%6 for i in ids}) < 3:
            continue
        x,y,z = [pairmask(rows[i]) for i in ids]
        if not finish[x,y] & z:
            continue
        for k,a in allowed:
            for l,b in allowed:
                if x & k and y & l and not a & b:
                    m = bit_for.get(63 ^ (a|b), 0)
                    if m & z:
                        return dict(zip(ids, [pairs[t.bit_length()-1] for t in (k,l,m)]))
    raise AssertionError("uncovered pentagon order")

def uniform(rows, cols):
    # cols[j] lists row IDs; the b0-b1 port on either rim is labeled 8.
    A = active_pairs(rows)
    target = {j:i for i,p in A.items() for j in p}
    starts = [min(i for i in A if i != target[j] and i in col)
              for j,col in enumerate(cols)]
    hept = []
    for col,s in zip(cols,starts):
        h = [int("4151415"[(t-col.index(s))%7]) for t in range(7)]
        hept.append(h)
    def strong(j,port):
        t = cols[j].index(port)
        return {hept[j][t-1], hept[j][t]} & {4,5}
    def flip(j):
        hept[j] = [9-c if c in (4,5) else c for c in hept[j]]
    for j in range(6):
        assert len(strong(j,target[j])) == 1
        if 4 in strong(j,target[j]):
            flip(j)
    assert target[0] != target[1] and len(strong(0,8)) == len(strong(1,8)) == 1
    if strong(0,8) == strong(1,8):
        for j in A[target[1]]:
            flip(j)
    assert strong(0,8).isdisjoint(strong(1,8))
    pent = []
    for i,row in enumerate(rows):
        for t,j in enumerate(row):
            h = row[(t+1)%5]
            if i in A and {j,h} != set(A[i]):
                continue
            free = {4,5} - strong(j,i) - strong(h,i)
            if free:
                w = [min(free),1,2,1,3]
                pent.append([w[(p-t)%5] for p in range(5)])
                break
        else:
            raise AssertionError("no pentagon pair")
    return A, starts, pent, hept

def verify(rows, cols, pent, hept):
    E, C = [], []
    def add(u,v,c):
        E.append(tuple(sorted((u,v))))
        C.append(c)
    for i,row in enumerate(rows):
        for t,j in enumerate(row):
            add((i,8+j),(8+j,i),0)
            add((i,8+j),(i,8+row[(t+1)%5]),pent[i][t])
    add((8,9),(9,8),0)
    for j,col in enumerate(cols):
        ports = [(8+j, x if x != 8 else 9-j) for x in col]
        for t,u in enumerate(ports):
            add(u,ports[(t+1)%7],hept[j][t])
    assert len(set(E)) == len(C) == 123
    d = Counter(v for e in E for v in e)
    assert len(d) == 82 and set(d.values()) == {3}
    for c in range(6):
        F = {e for e,a in zip(E,C) if c == a}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= 2:
            assert {e for e in E if all(v in U for v in e)} == F
    return tuple(C.count(c) for c in range(6))

if K is not None:
    print("Sufficient prefix:", K, "labeled rotation systems covered:", 12**8 * 360**6)
    rows0 = [tuple(j for j in range(6) if i%6 != j) for i in range(8)]
    cols0 = [tuple(i for i in range(8) if i%6 != j) + ((8,) if j<2 else ()) for j in range(6)]
    rng = Random(240218353)
    hist = Counter()
    for trial in range(4097):
        rows = [tuple(rng.sample(r,len(r))) if trial else r for r in rows0]
        cols = [tuple(rng.sample(r,len(r))) if trial else r for r in cols0]
        A, starts, pent, hept = uniform(rows,cols)
        sizes = verify(rows,cols,pent,hept)
        hist[sizes] += 1
        if trial == 0:
            print("Base certificate: active pairs", A, "heptagon starts", starts,
                  "all joins 0; forward pentagon and heptagon words",
                  ["".join(map(str,w)) for w in pent+hept], "sizes", sizes)
    print("Independent endpoint checks:",sum(hist.values()),"class-size histogram:", sorted(hist.items()))
else:
    print("Rainbow construction not universal; first residual row orders:",
          [options[i][k] for i,k in enumerate(bad[0])])
```
