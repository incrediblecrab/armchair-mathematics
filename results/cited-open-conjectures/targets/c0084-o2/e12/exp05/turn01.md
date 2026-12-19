```python
from collections import Counter
import numpy as np

L = 18
# Orbit of a regular dominant row vector in the simple-root basis.
# Right multiplication by each simple reflection uses its Cartan row.
states = [(1, 1, 1)]
ids = {states[0]: 0}
R = [[-1]*3]
parent, last = [-1], [-1]
cut = [0, 1]
for k in range(L):
    for g in range(cut[k], cut[k+1]):
        a, b, c = states[g]
        for s, v in enumerate(((-a,b+a,c+a), (a+3*b,-b,c+3*b), (a+c,b+c,-c))):
            if R[g][s] >= 0:
                continue
            h = ids.get(v)
            if h is None:
                h = len(states)
                ids[v] = h
                states.append(v)
                R.append([-1]*3)
                parent.append(g)
                last.append(s)
            R[g][s] = h
            R[h][s] = g
    cut.append(len(states))
N = len(states)
del states, ids
R = np.array(R, dtype=np.int32)
parent = np.array(parent, dtype=np.int32)
last = np.array(last, dtype=np.int8)
length = np.repeat(np.arange(L+1, dtype=np.int16), np.diff(cut))

def elem(word):
    v = 0
    for s in word:
        v = int(R[v,int(s)])
        assert v >= 0
    return v

def word(v):
    out = []
    while v:
        out.append(str(last[v]))
        v = parent[v]
    return ''.join(reversed(out))

X, P, M = "10201", "10210212", "21201201"
x, p, m = map(elem, (X,P,M))
assert [length[v] for v in (x,p,m)] == [5,8,8]
assert ''.join(P[i-1] for i in (1,2,3,5,7)) == X
assert P[::-1] == M and X[::-1] == X

# All downward reflection images, including nonreduced single deletions.
D = np.full((N,L), -1, dtype=np.int32)
for k in range(1,L+1):
    sl = slice(cut[k],cut[k+1])
    par, s = parent[sl], last[sl]
    D[sl,0] = par
    if k > 1:
        D[sl,1:k] = R[D[par,:k-1],s[:,None]]
    assert D[sl,:k].min() >= 0 and length[D[sl,:k]].max() < k

for name, v in ((P,p),(M,m)):
    ds = [elem(name[:j]+name[j+1:]) for j in range(len(name))]
    assert set(ds) == set(D[v,:8]) and x not in ds
    print("deletions", name, [(word(h),int(length[h])) for h in ds])

# Propagate marked-vertex and upward-star membership along all covers:
# bit i at w means the vertex tagged with bit i belongs to I_w.
seed = {x:1,p:2,m:4}
offset = 3
groups = []
for v in (x,p,m):
    hits = np.flatnonzero((D==v).any(axis=1))
    groups.append(((1<<len(hits))-1)<<offset)
    for j,h in enumerate(hits):
        seed[int(h)] = seed.get(int(h),0) | (1<<(offset+j))
    offset += len(hits)
bits = [0]*N
for k in range(1,L+1):
    for a in range(cut[k],cut[k+1],2048):
        b = min(a+2048,cut[k+1])
        d = D[a:b,:k]
        cov = np.where(length[d]==k-1,d,0)
        for g, row in enumerate(cov.tolist(),a):
            mask = seed.get(g,0)
            for h in row:
                mask |= bits[h]
            bits[g] = mask
assert bits[p]&1 and bits[m]&1
above = np.fromiter((bool(b&1) for b in bits),dtype=bool,count=N)

def defects(g):
    return tuple(int(length[v])+(bits[g]&mask).bit_count()-int(length[g])
                 for v,mask in zip((x,p,m),groups))

def upper_interval(g):
    row = np.array([g],dtype=np.int32)
    rows = [row]
    for k in range(int(length[g]),5,-1):
        down = np.unique(D[row,:k])
        row = down[(length[down]==k-1)&above[down]]
        rows.append(row)
    assert row.tolist() == [x]
    return np.concatenate(rows)

def scan(g):
    vs = upper_interval(g)
    down = D[vs].ravel()
    inc = np.bincount(down[down>=0],minlength=N)
    q = length[vs]+inc[vs]-length[g]
    assert q.min() >= 0
    markq = tuple(int(q[vs==v].item()) for v in (x,p,m))
    assert markq == defects(g)
    star = (D[vs]==x).any(axis=1)
    assert star.sum() == length[g]-5+markq[0]
    pos = np.flatnonzero(q>0)
    z = int(vs[pos[-1]]) if len(pos) else None
    return (len(vs),len(pos),z,int(q[pos[-1]]) if len(pos) else None,
            [(word(h),int(d)) for h,d in zip(vs[star],q[star])])

bylen = {}
hist = Counter()
zero_marks, detectors, best, examples = Counter(), Counter(), {}, {}
for k in range(8,L+1):
    n = nz = nm = npos = failures = 0
    minqx = minmarked = None
    for g in range(cut[k],cut[k+1]):
        if bits[g]&6 != 6:
            continue
        assert bits[g]&1
        n += 1
        qx, qp, qm = defects(g)
        assert min(qx,qp,qm) >= 0
        hist[qx] += 1
        minqx = qx if minqx is None else min(minqx,qx)
        marked = (qp>0)+(qm>0)
        if marked:
            minmarked = qx if minmarked is None else min(minmarked,qx)
        for label, good in (("any",True),("one_or_more_marks_positive",marked>0),
                            ("both_marks_positive",marked==2)):
            if good:
                key = (qx,k,g)
                if label not in best or key < best[label]:
                    best[label] = key
        if qx:
            continue
        nz += 1
        nm += bool(marked)
        zero_marks[qp,qm] += 1
        nv, npv, z, qz, star = scan(g)
        nd = sum(q>0 for h,q in star)
        if npv:
            npos += 1
            failures += nd==0
            detectors[bool(marked),nd] += 1
            label = ("marked" if marked else "unmarked", "detected" if nd else "FAIL")
            key = (nd,k,g)
            if label not in examples or key < examples[label][0]:
                examples[label] = (key,(word(g),defects(g),nv,npv,word(z),qz,star))
    bylen[k] = (n,minqx,minmarked,nz,nm,npos,failures)
print("ball_by_length",np.diff(cut).tolist())
print("length: (common,min_qx,min_qx_if_mark_positive,zero,zero_with_mark_positive,zero_with_any_positive,failure)",bylen)
print("common_qx_hist",sorted(hist.items()))
print("zero_mark_defects",sorted(zero_marks.items()))
print("positive_upper_interval: (marked_positive,number_positive_star):count",sorted(detectors.items()))
print("zero_examples (star gives defects)",examples)

# Independently build whole lower intervals by subwords for representative tops.
for g in sorted({v[-1] for v in best.values()} | {v[0][-1] for v in examples.values()}):
    I = {0}
    for s in word(g):
        I |= {int(R[h,int(s)]) for h in I}
    assert -1 not in I
    vs = np.array(sorted(I),dtype=np.int32)
    down = D[vs].ravel()
    inc = np.bincount(down[down>=0],minlength=N)
    deg = length+inc
    assert tuple(int(deg[v]-length[g]) for v in (x,p,m)) == defects(g)
    star = [(word(h),int(deg[h])) for h in vs[(D[vs]==x).any(axis=1)]]
    print("checked",word(g),"labels",[l for l,v in best.items() if v[-1]==g],
          "|I|",len(I),"degrees x,+,-",tuple(int(deg[v]) for v in (x,p,m)),
          "upward_star_degrees",star)
```
