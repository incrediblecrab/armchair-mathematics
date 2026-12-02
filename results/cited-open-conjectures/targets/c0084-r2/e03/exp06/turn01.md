```python
from collections import Counter, defaultdict, deque

O, C = (0, 0, 0), (3, 2, 1)
U = (-2, -2, 0)
J = (1, 2, 3)

def s(i, p, scale):
    a, b, c = p
    return ((scale-a, b, c), (b, a, c), (a, c, b), (a, b, -c))[i]

def act(word, p=C, scale=8):
    for i in word:  # application order, rightmost factor first
        p = s(i, p, scale)
    return p

def bfs(start, scale, generators, limit):
    words = {start: ()}
    queue = deque([start])
    while queue:
        p = queue.popleft()
        if len(words[p]) == limit:
            continue
        for i in generators:
            q = s(i, p, scale)
            if q not in words:
                words[q] = words[p] + (i,)
                queue.append(q)
    return words

siteword = bfs(O, 1, range(4), 21)
w0 = bfs(C, 8, J, 9)[tuple(-k for k in C)]
assert (len(w0), len(siteword[U])) == (9, 20)

def mword(a):
    return w0 + siteword[a]

def projected(a):
    sites = {O}
    for i in siteword[a]:
        sites |= {s(i, p, 1) for p in sites}
    return sites

universe = projected(U)
omega = {a: projected(a) for a in universe}
mp = {a: act(mword(a)) for a in universe}
L = {a: len(mword(a)) for a in universe}

def site(k):
    return tuple((v+4)//8 for v in k)

def orient(k):
    return tuple(v-8*b for v, b in zip(k, site(k)))

assert all(site(k) == a for a, k in mp.items())

# Independent full-group check. An element is identified by its image of
# the interior alcove point C/8. Keep a shortest subword for every element.
words = {C: ()}
for i in mword(U):
    for p, word in list(words.items()):
        q = s(i, p, 8)
        if q not in words or len(words[q]) > len(word)+1:
            words[q] = word + (i,)
assert len(words) == 48*len(universe)
assert all(len(words[k]) == L[a] for a, k in mp.items())

adj = {k: set() for k in words}
covers = {}
for k, word in words.items():
    down = {act(word[:j]+word[j+1:]) for j in range(len(word))}
    assert len(down) == len(word)
    assert all(len(words[p]) < len(word) for p in down)
    covers[k] = {p for p in down if len(words[p])+1 == len(word)}
    adj[k].update(down)
    for p in down:
        adj[p].add(k)

def interval(k):
    seen, todo = {k}, [k]
    while todo:
        fresh = covers[todo.pop()] - seen
        seen.update(fresh)
        todo.extend(fresh)
    return seen

# The unique reflection sending a to b acts on the displacement from a
# by a coordinate sign change or a signed interchange. Return its ACTUAL
# image of m(a), not the maximum at b.
def reflected(a, b):
    delta = tuple(v-u for u, v in zip(a, b))
    ix = [i for i, d in enumerate(delta) if d]
    r = list(orient(mp[a]))
    if len(ix) == 1:
        i, = ix
        r[i] = -r[i]
    elif len(ix) == 2:
        i, j = ix
        if abs(delta[i]) != abs(delta[j]):
            return None
        sign = -1 if delta[i] == delta[j] else 1
        r[i], r[j] = sign*r[j], sign*r[i]
    else:
        return None
    return tuple(8*v+h for v, h in zip(b, r))

edges = {a: {b: p for b in universe if (p := reflected(a, b)) is not None}
         for a in universe}

def shape(a):
    return tuple(sorted(map(abs, a), reverse=True))

X = sorted(a for a in universe if shape(a) == (1, 0, 0))
Z = sorted(a for a in universe if shape(a) == (1, 1, 0))
assert (len(X), len(Z)) == (6, 12)
assert {9+len(edges[a]) for a in X} == {37}
assert {9+len(edges[a]) for a in Z} == {39}

stats = defaultdict(Counter)
hist = Counter()
samples = {}
rescuehist = Counter()
excl = Counter()

def note(kind, rank, data):
    if kind not in samples or rank < samples[kind][0]:
        samples[kind] = (rank, data)

for v in sorted(universe, key=lambda a: (shape(a) != (2, 2, 0), -L[a], a)):
    if v == U:
        continue
    if all(s(i, mp[v], 8) in covers[mp[v]] for i in J):
        excl['strict spherical'] += 1
        continue
    scope = 'outer orbit' if shape(v) == (2, 2, 0) else 'other orbits'
    st = stats[scope]
    st['tops'] += 1
    V = omega[v]
    full = interval(mp[v])
    assert len(full) == 48*len(V) and {site(k) for k in full} == V
    d = {a: 9+len(V.intersection(edges[a])) for a in V}
    assert d[v] == L[v] and min(d.values()) >= L[v]
    assert all(d[a] == len(adj[mp[a]] & full) for a in V)
    active_top = False
    for a in X:
        if a not in V:
            continue
        zz = [b for b in Z if b in V and a in omega[b]]
        if not zz:
            continue
        active_top = True
        st['(x,v) with witness orientation above'] += 1
        qa = d[a]-L[v]
        h = 29-L[v]
        assert (37-d[a] == h+8) == (qa == 0)
        if qa == 0:
            st['zero (x,v)'] += 1
        positive = [b for b in zz if d[b] > L[v]]
        eligible = None
        if qa == 0 and positive:
            eligible = sorted((b, L[b], d[b]) for b, k in edges[a].items()
                              if b in V and k == mp[b] and L[b] > L[a])
            direct = {k for k in adj[mp[a]] & full
                      if len(words[k]) > L[a] and mp[site(k)] == k}
            assert direct == {mp[b] for b, _, _ in eligible}
            nrescue = sum(db > L[v] for _, _, db in eligible)
            st['zero (x,v) with positive witness'] += 1
            rescuehist[nrescue] += 1
            if nrescue == 0:
                st['counterexample (x,v)'] += 1
        for b in zz:
            qb = d[b]-L[v]
            trans = orient(mp[a]) == orient(mp[b])
            assert (39-d[b] <= h+9) == (qb > 0)
            st['triples'] += 1
            st['translation triples'] += int(trans)
            st['strict degree rises'] += int(qb > qa)
            st['zero-start triples'] += int(qa == 0)
            st['zero-to-positive triples'] += int(qa == 0 < qb)
            st['translation zero-to-positive triples'] += int(trans and qa == 0 < qb)
            hist[qa, qb] += 1
            data = (v, a, b, d[a], d[b], trans, eligible)
            if qa == 0 < qb:
                note('zero-to-positive', (nrescue, not trans, L[v], a, b), data)
            if qa == 0:
                note('best witness at zero start', (-qb, not trans, L[v], a, b), data)
            if qb > qa:
                note('rise with smallest base defect', (qa, not trans, -qb, L[v], a, b), data)
    st['tops with comparable triple'] += int(active_top)

def embed(bottom_point, topword):
    paths = {C: ()}
    for j, i in enumerate(topword):
        for p, path in list(paths.items()):
            q = s(i, p, 8)
            if q not in paths or len(paths[q]) > len(path)+1:
                paths[q] = path + (len(topword)-j,)
    pos = tuple(reversed(paths[bottom_point]))
    assert len(pos) == len(words[bottom_point])
    return pos

def prodword(a):
    return ''.join(map(str, reversed(mword(a))))

print('U:', prodword(U), 'length', L[U], 'sites', len(universe),
      'full elements', len(words), 'excluded', dict(excl))
for scope, st in stats.items():
    print(scope, dict(st))
print('zero-to-positive (x,v) by number of defective actual maximal upward neighbors:', dict(rescuehist))
print('witness defects at zero base:', {b:n for (a,b),n in sorted(hist.items()) if a == 0})
print('rise triples by base defect:', {a:sum(n for (u,b),n in hist.items() if u == a and b > u)
                                      for a in sorted({u for u,b in hist if b > u})})
for kind, (_, (v, a, b, da, db, trans, eligible)) in samples.items():
    print(kind, 'sites(x,z,v)', (a,b,v), 'product words', tuple(map(prodword,(a,b,v))),
          'lengths', (L[a],L[b],L[v]), 'degrees(x,z)', (da,db), 'translation', trans,
          'subword positions x in z, z in v', embed(mp[a],mword(b)), embed(mp[b],mword(v)))
    if eligible is not None:
        print('ALL eligible endpoints (site,length,degree):', eligible)
```
