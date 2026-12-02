```python
import numpy as np
from collections import Counter

adj = [(1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,)]
E = [tuple(int(i == j) for j in range(6)) for i in range(6)]

def pair(v, i):
    return 2*v[i] - sum(v[j] for j in adj[i])

roots = set(E)
queue = E.copy()
for v in queue:
    for i in range(6):
        u = list(v)
        u[i] -= pair(v, i)
        u = tuple(u)
        if u not in roots:
            roots.add(u)
            queue.append(u)
pos = sorted((v for v in roots if min(v) >= 0), key=lambda v: (sum(v), v))
assert len(roots) == 72 and len(pos) == 36
roots = pos + [tuple(-x for x in v) for v in pos]
ri = {v: i for i, v in enumerate(roots)}

def reflection(beta):
    col = [pair(beta, i) for i in range(6)]
    perm = []
    for v in roots:
        k = sum(a*b for a, b in zip(v, col))
        perm.append(ri[tuple(a-k*b for a, b in zip(v, beta))])
    return bytes(perm + list(range(72, 256)))

tabs = [reflection(beta) for beta in pos]
simple = [tabs[ri[v]] for v in E]
keys = [bytes(ri[v] for v in E)]
index = {keys[0]: 0}
length, parent, first = [0], [0], [0]
N = 51840
left = np.empty((N, 6), dtype=np.int32)
for g, key in enumerate(keys):
    for i, tab in enumerate(simple):
        h = key.translate(tab)
        j = index.get(h)
        if j is None:
            j = len(keys)
            index[h] = j
            keys.append(h)
            length.append(length[g]+1)
            parent.append(g)
            first.append(i)
        left[g, i] = j
assert len(keys) == N
L, parent, first = map(np.array, (length, parent, first))
ids = np.arange(N)
right = np.empty_like(left)
right[0] = left[0]
for k in range(1, 37):
    g = ids[L == k]
    right[g] = left[right[parent[g]], first[g][:, None]]
rs = [np.ascontiguousarray(right[:, i], dtype=np.intp) for i in range(6)]
T = np.stack([np.fromiter((index[u.translate(tab)] for u in keys),
                          dtype=np.int32, count=N) for tab in tabs], axis=1)
assert np.all((L[T] < L[:, None]).sum(axis=1) == L)

def word(g):
    out = []
    while g:
        out.append(first[g])
        g = parent[g]
    return out

def show(g):
    return ''.join(str(i+1) for i in word(g)) or 'e'

def append(g, digits):
    for s in digits:
        g = right[g, int(s)-1]
    return g

omega = int(L.argmax())
opp = ids.copy()
for i in reversed(word(omega)):
    opp = left[opp, i]
assert np.array_equal(L[opp], 36-L) and np.array_equal(opp[opp], ids)
asc = ((L[right] > L[:, None]) * (1 << np.arange(6))).sum(axis=1)

def nodes(mask):
    return ''.join(str(i+1) for i in range(6) if mask & (1 << i)) or '-'

def ideal(g):
    inside = np.zeros(N, dtype=bool)
    inside[0] = True
    for i in word(g):
        inside |= inside[rs[i]]
    return inside

def leq(a, b):
    a, b = a.copy(), b.copy()
    for _ in range(int(L[b].max(initial=0))):
        h = left[a, first[b]]
        a = np.where((b != 0) & (L[h] < L[a]), h, a)
        b = parent[b]
    return a == 0

V = append(ids, '13')
Bv = append(ids, '13254363243')
Cv = append(ids, '1254363243')
p0 = int(append(0, '2312634'))

def defect(U, A, r):
    return U[T[r]].sum(axis=-1) - (36-L[A])

def detail(p, tag):
    A, B, C = V[p], Bv[p], Cv[p]
    x, w = opp[B], opp[A]
    I = ideal(w)
    U = I[opp]
    interval = ids[U & ideal(B)]
    q = defect(U, A, interval)
    assert np.array_equal(q, I[T[opp[interval]]].sum(axis=1) - L[w])
    assert U[C] and ideal(B)[C] and C in T[B] and L[C] < L[B]
    K = asc[A] & asc[B]
    rows = []
    for j, d in enumerate(T[B]):
        if U[d] and L[d] < L[B]:
            rows.append((pos[j], int(d), int(defect(U, A, d)), (asc[d] & K) == K))
    direct = {int(y) for y in T[x] if I[y] and L[y] > L[x]
              and (asc[opp[y]] & K) == K}
    assert direct == {int(opp[d]) for _, d, _, eligible in rows if eligible}
    print(tag, 'p=', show(p), 'x=', show(x), 'w=', show(w),
          'lengths(x,w)=', (int(L[x]), int(L[w])), 'K=', nodes(K))
    print('r: (word,length,r alpha5,D_R(Omega r),Q)',
          [(show(r), int(L[r]), roots[keys[r][4]], nodes(asc[r]), int(defect(U,A,r)))
           for r in (A,B,C)])
    print('full interval Q histogram:', sorted(Counter(map(int,q)).items()))
    print('all eligible (beta at B, d=s_beta B, length(d), degree at Omega d):',
          [(beta,show(d),int(L[d]),int(qd+L[w])) for beta,d,qd,ok in rows if ok])
    print('all ineligible positive neighbors (d,Q):',
          [(show(d),qd) for _,d,qd,ok in rows if not ok and qd > 0])
    if np.any(q > 0):
        r = interval[np.flatnonzero(q > 0)[0]]
        print('positive witness r=',show(r),'z=Omega r=',show(opp[r]),
              'degree=',int(defect(U,A,r)+L[w]))
    print(flush=True)

detail(p0, 'EXPLICIT')

split = ((asc[V] & 16) != 0) & ((asc[Bv] & 16) != 0) & ((asc[Cv] & 16) == 0)
pp = ids[split & (L[Cv] < L[Bv])]
pp = pp[leq(V[pp], Cv[pp]) & leq(Cv[pp], Bv[pp])]
assert np.all((T[Bv[pp]] == Cv[pp,None]).any(axis=1)) and p0 in pp
old = (2 <= L[V[pp]]) & (L[V[pp]] <= 4)
print('prefixes with sign split:',int(split.sum()),
      'also A<=C<B:',len(pp),'skipped exhausted lengths 2..4:',int(old.sum()),flush=True)
pp = pp[~old]

base_old_detector = Counter()
outcomes = Counter()
eligible_counts = Counter()
best = None
fail = None
for p in pp:
    A, B, C = V[p], Bv[p], Cv[p]
    U = ideal(opp[A])[opp]
    qb, qc = map(int, defect(U,A,np.array([B,C])))
    assert qb >= 0 and qc >= 0
    base_old_detector[qb,qc] += 1
    if qb:
        outcomes['positive at x'] += 1
        continue
    K = asc[A] & asc[B]
    ds = T[B]
    ds = ds[U[ds] & (L[ds] < L[B])]
    dq = defect(U,A,ds)
    eligible = (asc[ds] & K) == K
    n = int(np.count_nonzero(eligible & (dq > 0)))
    if n:
        eligible_counts[n] += 1
        outcomes['zero at x, eligible detector'] += 1
        score = (n, -int(qc > 0), int(L[p]), int(p))
        if best is None or score < best:
            best = score
        continue
    if np.any(dq > 0):
        positive = True
    else:
        interval = ids[U & ideal(B)]
        positive = bool(np.any(defect(U,A,interval) > 0))
    if positive:
        outcomes['COUNTEREXAMPLE'] += 1
        if fail is None:
            fail = int(p)
            detail(fail, 'FIRST COUNTEREXAMPLE')
    else:
        outcomes['zero throughout interval'] += 1

print('family size:',len(pp),'(Q(B),Q(C)) frequencies:',sorted(base_old_detector.items()))
print('outcomes:',dict(outcomes),'eligible positive neighbor multiplicities:',sorted(eligible_counts.items()))
if best is not None and best[-1] != p0:
    detail(best[-1], 'TIGHTEST DETECTED')
```
