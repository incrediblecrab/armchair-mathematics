```python
from collections import Counter
from functools import cache

# Cross-tab the adjacent-slice results: a positive ambient neighbor in the
# coset need not, by itself, certify that the degree rose inside that slice.
seed = "bcabcabd"
L = len(seed) + 6
E = (1, 1, 1, 1)

def step(v, s):
    a, b, c, d = v
    if s == 0: return -a, b+a, c, d
    if s == 1: return a+b, -b, c+2*b, d+3*b
    if s == 2: return a, b+c, -c, d
    return a, b+d, c, -d

V, ids, W, R = [E], {E: 0}, [()], []
for u, v in enumerate(V):
    row = []
    for s in range(4):
        if len(W[u]) == L and v[s] > 0:
            row.append(-1)
            continue
        h = step(v, s)
        t = ids.get(h)
        if t is None:
            assert v[s] > 0
            t = ids[h] = len(V)
            V.append(h)
            W.append(W[u]+(s,))
        row.append(t)
    R.append(row)

def val(word):
    u = 0
    for s in word:
        u = R[u][s]
        assert u >= 0
    return u

def enc(s): return tuple(ord(c)-97 for c in s)
def name(u): return ''.join('abcd'[s] for s in W[u]) or 'e'

N = len(W)
n = list(map(len,W))
I, up, covers = [1]*N, [0]*N, [() for _ in W]
match = [0]*N
for u in range(1,N):
    word = W[u]
    down = {val(word[:i]+word[i+1:]) for i in range(n[u])}
    assert len(down) == n[u] and all(n[t] < n[u] for t in down)
    covers[u] = [t for t in down if n[t]+1 == n[u]]
    bit = 1 << u
    ideal = bit
    for t in down:
        up[t] |= bit
    for t in covers[u]:
        ideal |= I[t]
    I[u] = ideal
    match[u] = max(
        match[t] + int(match[t] < len(seed) and seed[match[t]] == 'abcd'[s])
        for s,t in enumerate(R[u]) if t >= 0 and n[t] < n[u])

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(elts): return sum(1 << t for t in set(elts))

x, y = val(enc("bcb")), val(enc("bcbd"))
alt = ("bab","c")
levels = [{val(enc(''.join(alt[(i+t)%2] for i in range(k))+'bcbd'))
           for t in range(2)} for k in range(5)]
M = set.union(*levels)
assert [len(a) for a in levels] == [1,2,2,2,1] and len(M) == 8
assert x in covers[y] and x not in M
layer = list(map(mask,levels))
stats = {}
best = None
for w in range(N):
    if match[w] != len(seed): continue
    iw, l = I[w], n[w]
    profile = tuple((iw & b).bit_count() for b in layer)
    st = stats.setdefault(profile,Counter())
    st['tops'] += 1
    @cache
    def deg(t):
        return n[t]+(up[t]&iw).bit_count()
    if deg(y) != l: continue
    st['zero_y'] += 1
    S = {t for t in M if (iw >> t)&1}
    def sd(t):
        return sum(((up[t]>>v) | (up[v]>>t)) & 1 for v in S)
    pos = [t for t in S if ((up[y] >> t)&1) and deg(t)>l]
    if not pos: continue
    st['ambient_positive_slice_neighbor'] += 1
    rising = [t for t in pos if sd(t)>sd(y)]
    if not rising: continue
    st['verified_rise_and_ambient_positive'] += 1
    for a in covers[y]:
        if a in M: continue
        st['outside_covers'] += 1
        if deg(a) != l: continue
        h = sum(deg(t)>l for t in bits(iw & up[a]))
        st[f'zero_outside_covers_{h}_detectors'] += 1
        if a == x: st[f'designated_x_{h}_detectors'] += 1
        z = min(rising,key=lambda t:(n[t],name(t)))
        key = (h,l,name(w),name(a))
        if best is None or key < best[0]:
            best = (key,dict(w=name(w),x=name(a),y=name(y),z=name(z),
                slice=sorted((name(t),sd(t),deg(t)) for t in S),
                interval=iw.bit_count(),x_degree=deg(a),
                x_up=sorted((name(t),deg(t)) for t in bits(iw & up[a]))))
for profile, st in sorted(stats.items()):
    print(profile,dict(st))
print('best actual slice rise',best)
```
