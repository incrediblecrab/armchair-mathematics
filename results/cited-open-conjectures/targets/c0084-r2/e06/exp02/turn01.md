```python
from collections import Counter
from itertools import combinations

D = 16
P0 = (1, 1, 0, 0)       # site coordinates in halves
b = (4, 3, 2, 1)         # interior alcove coordinates in tenths
X0 = (6, 7, -2, -1)      # w0(J)b, w0(J) = 01013434
ij = list(combinations(range(4), 2))

def simple(v, g, scale):
    a = list(v)
    if g == 0:
        a[0] = scale - a[0]
    elif g == 4:
        a[3] = -a[3]
    else:
        a[g-1], a[g] = a[g], a[g-1]
    return tuple(a)

def length(a):
    return sum(abs(t//5) for t in a) + sum(
        abs((a[i]-a[j])//10) + abs((a[i]+a[j])//10) for i,j in ij)

def mirror(p, q):
    diff = [i for i in range(4) if p[i] != q[i]]
    if len(diff) == 1:
        i, = diff
        h = p[i] + q[i]
        if h % 2 == 0:
            return i, -1, 0, h//2       # 2a_i = k
    if len(diff) == 2:
        i,j = diff
        di, dj = q[i]-p[i], q[j]-p[j]
        if abs(di) == abs(dj):
            s = -dj//di
            h = q[i]-s*p[j]
            if h % 2 == 0:
                return i, j, s, h//2    # a_i - s*a_j = k
    return None

def reflect(a, r, scale):
    i,j,s,k = r
    v = list(a)
    if j == -1:
        v[i] = scale*k-a[i]
    else:
        v[i],v[j] = s*a[j]+scale*k, s*(a[i]-scale*k)
    return tuple(v)

def bits(mask):
    while mask:
        h = mask & -mask
        yield h.bit_length()-1
        mask ^= h

swap = (0,3,1,0)
U = reflect(X0, swap, 10)
def seed_action(a):
    return reflect((10-a[0],10-a[1],-a[2],-a[3]), swap, 10)
print("seed: x*b, rx*b (tenths), lengths, right descents of rx:",
      X0, U, (length(X0), length(U)),
      [j for j in range(5) if length(seed_action(simple(b,j,10))) < length(U)])
assert length(U) > length(X0) == 8

# BFS on sites gives shortest representatives. Prepending its generators to
# w0(J) gives each maximum; its image of b identifies the actual element.
sites, X, words, depth, parent = [P0], [X0], [""], [0], [None]
index = {P0:0}
for t,p in enumerate(sites):
    if depth[t] == D:
        break
    for g in range(5):
        q = simple(p,g,2)
        if q not in index:
            index[q] = len(sites)
            sites.append(q)
            X.append(simple(X[t],g,10))
            words.append(str(g)+words[t])
            depth.append(depth[t]+1)
            parent.append((t,g))

n = len(sites)
assert all(length(X[i]) == depth[i]+8 for i in range(n))
I = [1]
for t in range(1,n):
    h,g = parent[t]
    m = I[h]
    for i in bits(I[h]):
        m |= 1 << index[simple(sites[i],g,2)]
    I.append(m)                     # all projected subwords of words[t]

adj, up, mix, eligible = ([0]*n for _ in range(4))
for j in range(1,n):
    for i in range(j):
        r = mirror(sites[i],sites[j])
        if r is None:
            continue
        assert reflect(sites[i],r,2) == sites[j]
        u = reflect(X[i],r,10)
        assert depth[i] < depth[j] and length(u) > length(X[i])
        assert (I[j] >> i) & 1
        adj[i] |= 1<<j
        adj[j] |= 1<<i
        up[i] |= 1<<j
        a,c,_,_ = r
        if c != -1 and (sites[i][a]-sites[i][c]) % 2:
            mix[i] |= 1<<j
        if u == X[j]:
            eligible[i] |= 1<<j

seed = index[reflect(P0,swap,2)]
assert not (eligible[0] >> seed)&1
print("seed target: doubled site, maximal word, lift length:",
      sites[seed], words[seed]+"01013434", length(X[seed]))
print("tops by minimal length:", sorted(Counter(depth).items()))

def describe(t,i,pos,deg):
    A = up[i] & I[t]
    E = eligible[i] & I[t]
    def endpoint(j):
        r = mirror(sites[i],sites[j])
        return (sites[j], r, length(reflect(X[i],r,10)), depth[j]+8, deg[j])
    z = next(j for j in bits(pos) if (I[j]>>i)&1)
    return dict(top=(sites[t],words[t]+"01013434",depth[t]+8),
                start=(sites[i],words[i]+"01013434",depth[i]+8,deg[i]),
                interval_sites=I[t].bit_count(),
                positive_witness=(sites[z],words[z]+"01013434",deg[z]),
                positive_ineligible=[endpoint(j) for j in bits(A & pos & ~E)],
                eligible_all=[endpoint(j) for j in bits(E)])

counts = Counter()
examples = {}
def save(label,score,t,i,pos,deg):
    if label not in examples or score > examples[label][0]:
        examples[label] = (score,describe(t,i,pos,deg))

for t in range(n):
    if t and depth[t] == 13 and depth[t-1] == 12:
        print("cumulative through 12:", dict(sorted(counts.items())), flush=True)
    m,L = I[t],depth[t]+8
    deg = {i:8+(adj[i]&m).bit_count() for i in bits(m)}
    assert deg[t] == L and min(deg.values()) == L
    pos = below_positive = 0
    for i,d in deg.items():
        if d > L:
            pos |= 1<<i
            below_positive |= I[i]
    counts['tops'] += 1
    counts['pairs_including_equality'] += len(deg)
    counts['zero_starts'] += len(deg)-pos.bit_count()
    if (m>>seed)&1:
        counts['seed_edge_present'] += 1
        if deg[0] == L:
            counts['seed_edge_present_zero_base'] += 1
            if deg[seed] > L:
                counts['seed_edge_present_zero_base_positive_endpoint'] += 1
                save('displayed_positive_edge',(-t,),t,0,pos,deg)
    for i in bits(below_positive & ~pos):
        counts['critical'] += 1
        pm = mix[i] & pos
        det = eligible[i] & pos
        dm = pm & det
        if pm:
            counts['positive_mixed'] += 1
            if not dm:
                counts['positive_mixed_no_eligible_positive_mixed'] += 1
                if det:
                    counts['rescued_nonmixed'] += 1
        if det:
            counts['detected'] += 1
            jump = min(depth[j]-depth[i] for j in bits(det))
            counts['shortest_detector_jump_'+str(jump)] += 1
            if pm & ~det:
                save('blocked_mixed_with_rescue',
                     (int(not dm), jump, -det.bit_count(), -depth[t], -t, -i),
                     t,i,pos,deg)
            save('hardest_critical',(jump,-det.bit_count(),-depth[t],-t,-i),t,i,pos,deg)
        else:
            counts['failures'] += 1
            save('FAILURE',(int(bool(pm)),-depth[t],-t,-i),t,i,pos,deg)

print("cumulative through 16:", dict(sorted(counts.items())))
print("endpoint rows = (doubled site, zero-based mirror (i,j,s,k), actual rx length, maximum length, full degree)")
for label,(score,cert) in examples.items():
    print(label, cert)
```
