```python
from collections import Counter

L = 30
abc = "abc"

# (p,q,r,d,i,j) acts by (X,Y) -> (pX+qY+i,rX+dY+j).
def right(g):
    p,q,r,d,i,j = g
    return ((-p,q,-r,d,i+p,j+r), (q,p,d,r,i,j), (p,-q,r,-d,i,j))

E = [(1,0,0,1,0,0)]
idx = {E[0]: 0}
word = [""]
for u,g in enumerate(E):
    if len(word[u]) < L:
        for s,h in enumerate(right(g)):
            if h not in idx:
                idx[h] = len(E)
                E.append(h)
                word.append(word[u] + abc[s])

n = len(E)
R = [[idx.get(h,-1) for h in right(g)] for g in E]
length = list(map(len,word))
bit = [1 << u for u in range(n)]

def ids(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def product(chars):
    u = 0
    for ch in chars:
        u = R[u][ord(ch)-97]
        assert u >= 0
    return u

# Subword ideals and all downward reflection edges, not just covers.
I = [1] + [0]*(n-1)
up = [0]*n
down = [0]*n
for y in range(1,n):
    h = word[y]
    v,s = product(h[:-1]), ord(h[-1])-97
    m = I[v]
    for u in ids(I[v]):
        assert R[u][s] >= 0
        m |= bit[R[u][s]]
    I[y] = m
    cover_ideal = bit[y]
    for j in range(len(h)):
        u = product(h[:j]+h[j+1:])
        assert length[u] < length[y] and not (down[y] & bit[u])
        down[y] |= bit[u]
        up[u] |= bit[y]
        if length[u]+1 == length[y]:
            cover_ideal |= I[u]
    assert cover_ideal == I[y] and down[y].bit_count() == length[y]

# Independent direct left multiplication by the four families of affine
# mirrors. For endpoints in the ball, the translation offset is at most 2M.
M = max(max(abs(i),abs(j)) for *_,i,j in E)
adj = [a|b for a,b in zip(up,down)]
for u,(p,q,r,d,i,j) in enumerate(E):
    direct = 0
    for k in range(-2*M,2*M+1):
        for h in ((-p,-q,r,d,k-i,j), (p,q,-r,-d,i,k-j),
                  (r,d,p,q,j+k,i-k), (-r,-d,-p,-q,k-j,k-i)):
            y = idx.get(h)
            if y is not None:
                direct |= bit[y]
    assert direct == adj[u]

rank = [0]*(L+1)
above = [0]*n
positive = [0]*n
for w in range(n):
    rank[length[w]] |= bit[w]
    for u in ids(I[w]):
        above[u] |= bit[w]
        deg = (adj[u] & I[w]).bit_count()
        assert deg >= length[w]
        if deg > length[w]:
            positive[w] |= bit[u]

tops = []
for w in range(1,n):
    desc = [s for s,v in enumerate(R[w]) if v >= 0 and length[v] < length[w]]
    if len(desc) == 1:
        s = desc[0]
        v = R[w][s]
        assert all(R[u][s] >= 0 and I[w] & bit[R[u][s]] and
                   (adj[u]&I[w]).bit_count() == (adj[R[u][s]]&I[w]).bit_count()
                   for u in ids(I[w]))
        tops.append((w,v,s))
tc = Counter(abc[s] for w,v,s in tops)
print("ball",n,"one-descent tops",dict(sorted(tc.items())))
assert tc == {"a":175,"b":330,"c":175}

stats = {}
retained_hist = {}
examples = {}
for k in range(5,9):
    C = stats[k] = Counter()
    H = retained_hist[k] = Counter()
    for w,v,s in tops:
        if length[w] < k:
            continue
        new = I[w] & ~I[v]
        for x in ids(I[v] & rank[length[w]-k]):
            C["starts"] += 1
            if positive[v] & bit[x]:
                continue
            C["old_zero"] += 1
            old = up[x] & positive[v]
            if not old:
                continue
            C["old_detector"] += 1
            Bx = (adj[x] & new).bit_count()
            erased = not (old & positive[w])
            assert erased == all((adj[u]&I[v]).bit_count()-length[v] == 1
                                 and not (adj[u]&new) for u in ids(old))
            C["erased_before_Bx_filter"] += erased
            if Bx != 1:
                continue
            assert not (bit[x] & positive[w])
            C["Bx1"] += 1
            left = (old & positive[w]).bit_count()
            H[old.bit_count(), left] += 1
            if left < old.bit_count():
                C["at_least_one_erased"] += 1
                examples.setdefault("partial erasure" if left else "complete erasure",
                                    (w,v,s,x))
            if not erased:
                continue
            C["all_erased"] += 1
            pos_above = above[x] & positive[w]
            replacements = up[x] & positive[w]
            assert not (replacements & old)
            C["positive_above"] += bool(pos_above)
            C["same_vertex_positive_in_both"] += bool(pos_above & positive[v])
            C["replacement"] += bool(replacements)
            C["old_regular_became_detector"] += bool(replacements & I[v])
            C["newly_admitted_detector"] += bool(replacements & new)
            if pos_above:
                key = "replacement" if replacements else "COUNTEREXAMPLE"
                examples.setdefault(key,(w,v,s,x))
                C["counterexample"] += not replacements

cols = ("starts","old_zero","old_detector","erased_before_Bx_filter","Bx1",
        "at_least_one_erased","all_erased","positive_above",
        "same_vertex_positive_in_both","replacement","old_regular_became_detector",
        "newly_admitted_detector","counterexample")
print("final_corank",*cols)
for k,C in stats.items():
    print(k,*(C[h] for h in cols))
print("Counts of (number of old detectors, number retained), after B(x)=1:")
for k,H in retained_hist.items():
    print(k,sorted(H.items()))

def name(u):
    return word[u] or "e"

for key,(w,v,s,x) in examples.items():
    star = up[x] & I[w]
    z = next(ids(above[x] & positive[w]),None)
    print(key,"v,s,w,x,z:",name(v),abc[s],name(w),name(x),
          name(z) if z is not None else "-", "length(w):",length[w])
    print("vertex length old_degree B final_degree final_defect")
    for u in [x,*ids(star)] + ([z] if z is not None and not (star & bit[z]) else []):
        dw = (adj[u]&I[w]).bit_count()
        dv = (adj[u]&I[v]).bit_count() if I[v]&bit[u] else None
        print(name(u),length[u],dv,dw-dv if dv is not None else "-",dw,dw-length[w])
```
