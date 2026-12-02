```python
import numpy as np
from collections import Counter

A = 2*np.eye(8, dtype=np.int32)
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
I = [1,2,4]                       # zero-based Bourbaki nodes 2,3,5
J = [0,3,5,6,7]
eye = np.eye(8, dtype=np.int32)
roots = set(map(tuple,eye))
queue = list(roots)
for v in queue:
    v = np.array(v)
    for j in np.flatnonzero(v @ A == -1):
        u = tuple(v + eye[j])
        if u not in roots:
            roots.add(u)
            queue.append(u)
R = np.array(sorted(roots), dtype=np.int32)
n = len(R)
assert n == 120
RA = R @ A
D = RA @ R.T
signed = np.concatenate((R,-R))
index = {tuple(v):i for i,v in enumerate(signed)}
act = np.array([[index[tuple(u)] for u in signed - ((signed @ h)[:,None])*b]
                for b,h in zip(R,RA)], dtype=np.int32)
simple = np.array([index[tuple(v)] for v in eye])
sact = np.vstack((act[simple],np.arange(2*n,dtype=np.int32)))
tinv = (act[:,:n] >= n).astype(np.int32)
tlen = tinv.sum(axis=1)
assert np.all(D.diagonal()==2) and np.all(tlen[simple]==1)

# flags[k][b] is s_b omega_i in Dynkin labels. E[k][b,t] gives
# the exit at s_t s_b omega_i: -2 means outside, -1 means no exit.
flags, E = [], []
for i in I:
    f = eye[i] - R[:,i,None]*RA
    lookup = {tuple(f[b]):b for b in range(n) if R[b,i]>0}
    assert len(lookup)==np.count_nonzero(R[:,i])
    lookup[tuple(eye[i])] = -2
    table = np.empty((n,n),dtype=np.int32)
    for b in range(n):
        table[b] = [lookup.get(tuple(v),-1)
                    for v in f[b] - (R @ f[b])[:,None]*RA]
    flags.append(f)
    E.append(table)

def compatible(i,j):
    b = R[:,i,None]
    c = R[None,:,j]
    return ((b>0) & (c>0) & ~np.eye(n,dtype=bool) &
            (b*c*D == b*R[:,j,None] + c*R[None,:,i]))

ij, ik, jk = [compatible(I[p],I[q]) for p,q in [(0,1),(0,2),(1,2)]]
triples = np.argwhere(ij[:,:,None] & ik[:,None,:] & jk[None,:,:])
print("Gram-compatible ordered distinct exit triples:",len(triples),flush=True)

stats = Counter()
hist = Counter()
coverhist = Counter()
best = None
bestkey = None
Aext = np.vstack((A,np.zeros(8,dtype=np.int32)))
for start in range(0,len(triples),256):
    B = triples[start:start+256]
    m = len(B)
    row = np.arange(m)
    F = np.stack([flags[k][B[:,k]] for k in range(3)],axis=1)
    C = F.copy()
    steps = []
    while True:
        neg = C.sum(axis=1)<0
        if not neg.any():
            break
        s = np.where(neg.any(axis=1),neg.argmax(axis=1),8)
        steps.append(s)
        assert len(steps)<=120
        C -= C[row,:,np.minimum(s,7)][:,:,None]*Aext[s,None,:]
    good = (C==eye[I]).all(axis=(1,2))
    if not good.any():
        continue
    # a = s_first ... s_last. Apply it to each simple root.
    cols = np.tile(simple,(m,1))
    for s in reversed(steps):
        cols = sact[s[:,None],cols]
    assert np.all(cols[good][:,J]<n)
    for h in np.flatnonzero(good):
        b = B[h]
        word = [int(s[h])+1 for s in steps if s[h]!=8]
        L = len(word)
        linv = R @ F[h].sum(axis=0) < 0
        assert linv.sum()==L
        len_ta = L + tlen - 2*(tinv @ linv.astype(np.int32))
        assert np.array_equal(len_ta<L,linv)
        maximal = (act[:,cols[h,J]]<n).all(axis=1)
        ex = np.stack([E[k][b[k]] for k in range(3)])
        inside = (ex!=-2).all(axis=0)
        assert set(np.flatnonzero(~inside))==set(b) and inside.sum()==117
        count = (ex[0]>=0).astype(int)
        count += (ex[1]>=0) & (ex[1]!=ex[0])
        count += (ex[2]>=0) & (ex[2]!=ex[0]) & (ex[2]!=ex[1])
        deg = n-count
        up = linv & inside
        det = up & (deg>117)
        jd = det & maximal
        jc = jd & (len_ta==L-1)
        jm = up & maximal
        stats["zero starts"] += 1
        if not det.any():
            continue
        stats["eligible"] += 1
        stats["positive upward edges"] += int(det.sum())
        stats["positive upward maximal edges"] += int(jd.sum())
        stats["eligible without maximal detector"] += int(not jd.any())
        stats["eligible without detecting maximal cover"] += int(not jc.any())
        stats["eligible without simple-left maximal detector"] += int(not jd[simple].any())
        hist[int(jd.sum())] += 1
        coverhist[int(jc.sum())] += 1
        single = (ex==-1) & (linv & maximal)[None,:]
        blocked = single & ~inside
        lost = single.any(axis=1) & ~(single & inside).any(axis=1)
        stats["eligible with a blocked single-cut maximal detector"] += int(blocked.any())
        stats["eligible losing all maximal detectors of some active cut"] += int(lost.any())
        stats["blocked (start,cut,label) incidences"] += int(blocked.sum())
        stats["positive maximal edges due only to coincident exits"] += int((jd & ~(ex==-1).any(axis=0)).sum())
        key = (int(jd.sum()), -int(lost.sum()), -int(blocked.sum()), int(jm.sum()), -int(det.sum()))
        if bestkey is None or key<bestkey:
            bestkey = key
            root = lambda t: tuple(map(int,R[t]))
            witness = int(np.flatnonzero(det)[0])
            rec = lambda t: (root(t), int(120-len_ta[t]), int(deg[t]))
            best = dict(
                a_word=''.join(map(str,word)), length_x=120-L,
                exits_at_x=[root(t) for t in b],
                ordinary_positive_witness=rec(witness),
                all_upward_maximal=[rec(t) for t in np.flatnonzero(jm)],
                blocked_single_cut_moves=[(I[k]+1,root(t),[I[p]+1 for p in range(3) if ex[p,t]==-2])
                                          for k,t in zip(*np.nonzero(blocked))],
                ordinary_positive_count=int(det.sum()))
print("counts:",dict(stats))
print("eligible by # maximal detectors:",sorted(hist.items()))
print("eligible by # detecting maximal covers:",sorted(coverhist.items()))
print("best case (x=w0 a; each neighbor is (left root, length, full degree)):",best)
```
