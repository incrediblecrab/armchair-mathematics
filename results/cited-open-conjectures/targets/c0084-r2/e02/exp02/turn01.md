```python
from collections import Counter, defaultdict
from itertools import combinations
import numpy as np

L = 14
def step(v, s):
    a, b, c, d = v
    return ((d-4,b,c,a+4), (b,a,c,d), (a,c,b,d), (a,b,d,c))[s]

E = (1,2,3,4)
V, word, idx = [E], [()], {E: 0}
for i, v in enumerate(V):
    if len(word[i]) < L:
        for s in range(4):
            h = step(v,s)
            if h not in idx:
                idx[h] = len(V)
                V.append(h)
                word.append(word[i]+(s,))
N = len(V)
ell = list(map(len,word))
assert all(sum(abs((v[j]-v[i])//4) for i,j in combinations(range(4),2)) == n
           for v,n in zip(V,ell))
R = [[idx.get(step(v,s),-1) for s in range(4)] for v in V]
def bits(b):
    while b:
        h = b & -b
        yield h.bit_length()-1
        b ^= h

ideal = [1]*N
down, up = [0]*N, [0]*N
for y in range(1,N):
    a = word[y]
    s = a[-1]
    prev = R[y][s]
    I = ideal[prev]
    for b in bits(ideal[prev]):
        j = R[b][s]
        assert j >= 0
        I |= 1 << j
    ideal[y] = I
    for k in range(len(a)):
        b = 0
        for t in a[:k]+a[k+1:]:
            b = R[b][t]
            assert b >= 0
        assert ell[b] < ell[y] and I >> b & 1
        down[y] |= 1 << b
        up[b] |= 1 << y
    assert down[y].bit_count() == ell[y]

# Independent edge check: every affine right reflection exchanges two window
# positions, with shifts +4k,-4k; conjugation gives a left reflection.
lo, hi = min(map(min,V)), max(map(max,V))
for y,v in enumerate(V):
    direct = set()
    for i,j in combinations(range(4),2):
        for k in range(-((v[j]-lo)//4), (hi-v[j])//4+1):
            h = list(v)
            h[i], h[j] = v[j]+4*k, v[i]-4*k
            b = idx.get(tuple(h))
            if b is not None and ell[b] < ell[y]:
                direct.add(b)
    assert direct == set(bits(down[y]))

# Independent interval check via Prop. 6.2. Periodicity reduces p to 1..4.
# Below lo-4 all four columns contribute and balance makes the rank universal;
# above hi every rank is zero.
rank = np.array([[sum(max(0,(v[i]-q)//4+1-int(i+1>p)) for i in range(4))
                  for p in range(1,5) for q in range(lo-4,hi+2)] for v in V],
                dtype=np.int16)
maximal = [v[0]>v[1] and v[2]>v[3] for v in V]
lost = [v[0]<v[1] and v[2]<v[3] for v in V]
M = sum(1<<i for i in range(N) if maximal[i])
A = sum(1<<i for i in range(N) if lost[i])
tops = [i for i in range(N) if maximal[i] and len(set(word[i]))==4]

keys = ('tops','starts','zero','zero_interior','zero_both_loss',
        'positive_both_loss_pairs','positive_both_loss_triples',
        'target_failures','all_failures')
rows = defaultdict(Counter)
eligible_positive_hist = Counter()
best = {}
match_records = []
def record(label, score, w,x,u,eligible,deg):
    if label in best and best[label][0] <= score:
        return
    z = idx[step(step(V[u],1),3)] if lost[u] else u
    if lost[u]:
        assert ideal[z] >> u & 1 and ideal[w] >> z & 1 and deg[z]==deg[u]
        assert not (up[x] >> z & 1)
    def info(i):
        return (V[i], ''.join(map(str,word[i])), ell[i], deg[i])
    best[label] = (score, dict(w=info(w), x=info(x), u=info(u), z=info(z),
                               eligible=[info(y) for y in eligible]))

for w in tops:
    n, I = ell[w], ideal[w]
    assert set(np.flatnonzero(np.all(rank <= rank[w],axis=1)).tolist()) == set(bits(I))
    C = rows[n]
    C['tops'] += 1
    deg = {v:ell[v]+(up[v]&I).bit_count() for v in bits(I)}
    assert min(deg.values()) == n
    assert all(deg[v]==deg[R[v][s]] for v in deg for s in (1,3))
    pos = sum(1<<v for v in deg if deg[v]>n)
    below_pos = 0
    for v in bits(pos):
        below_pos |= ideal[v]
    for x in bits(I&M):
        C['starts'] += 1
        if deg[x] != n:
            continue
        C['zero'] += 1
        neighbors = up[x]&I
        both = neighbors&A
        target = both&pos
        elig = neighbors&M
        good = elig&pos
        interior = bool(below_pos >> x & 1)
        C['zero_interior'] += interior
        C['zero_both_loss'] += bool(both)
        C['positive_both_loss_pairs'] += bool(target)
        C['positive_both_loss_triples'] += target.bit_count()
        C['target_failures'] += bool(target and not good)
        C['all_failures'] += interior and not good
        if both and not target:
            u = next(bits(both))
            record('both_lost_but_u_regular',(not interior,n,ell[x],x),w,x,u,list(bits(elig)),deg)
        if target:
            eligible = list(bits(elig))
            match_records.append((V[w],V[x],[(V[u],deg[u]) for u in bits(target)],
                                  [(V[y],deg[y]) for y in eligible]))
            eligible_positive_hist[good.bit_count()] += 1
            u = next(bits(target))
            record('target',(good.bit_count(),n,len(eligible),ell[x],x),w,x,u,eligible,deg)
        if interior and not good:
            u = next((v for v in bits(target or pos) if ideal[v] >> x & 1))
            record('counterexample',(not bool(target),n,ell[x],x),w,x,u,list(bits(elig)),deg)
        elif interior and not target:
            u = next(bits(good))
            record('ordinary_lookup_witness',(n,good.bit_count(),elig.bit_count(),x),
                   w,x,u,list(bits(elig)),deg)

print('ball size:',N,'; row columns:',*keys)
for n in sorted(rows):
    print(n,*(rows[n][k] for k in keys))
total = sum(rows.values(),Counter())
print('TOTAL',*(total[k] for k in keys))
print('target pairs grouped by number of defective eligible neighbors:',sorted(eligible_positive_hist.items()))
print('Example entries are (window, reduced word, length, full interval degree).')
for label,(_,example) in best.items():
    print(label,example)
```
