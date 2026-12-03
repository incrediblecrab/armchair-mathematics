```python
# Count genuine folded detectors separately from endpoints that first become
# positive in E6. Classify each original detector by BOTH unfolded defects.
from collections import Counter
import numpy as np

adj = ((1,), (0,2), (1,3,5), (2,4), (3,), (2,))
sigma = (4,3,2,1,0,5)
blocks = ((0,4),(1,3),(2,),(5,))
def s(i,p):
    a = list(p)
    a[i] = -p[i]
    for j in adj[i]:
        a[j] += p[i]
    return tuple(a)
def act(seq,p):
    for i in reversed(seq):
        p = s(i,p)
    return p
eta, rho = (0,1,0,1,0,0), (1,)*6
wJ = (0,4,2,5,2)
P, idx, ew, mx = [eta], {eta:0}, [()], [act(wJ,rho)]
for a,p in enumerate(P):
    for i in range(6):
        h = s(i,p)
        if h not in idx:
            idx[h] = len(P)
            P.append(h)
            ew.append((i,)+ew[a])
            mx.append(s(i,mx[a]))
assert len(P)==2160 and len(set(mx))==2160
G = np.array([[idx[s(i,p)] for p in P] for i in range(6)])
F, fi, fw = [0], {0:0}, [()]
for a,g in enumerate(F):
    for c,seq in enumerate(blocks):
        h = idx[act(seq,P[g])]
        if h not in fi:
            fi[h] = len(F)
            F.append(h)
            fw.append((c,)+fw[a])
assert len(F)==96
FG = np.array([[fi[idx[act(seq,P[g])]] for g in F] for seq in blocks])

B = [tuple(int(i==j) for i in range(6)) for j in range(6)]
seen = set(B)
for b in B:
    for i in range(6):
        v = list(b)
        v[i] = sum(b[j] for j in adj[i])-b[i]
        h = tuple(v)
        if min(h)>=0 and h not in seen:
            B.append(h)
            seen.add(h)
delta = {b:tuple(2*b[i]-sum(b[j] for j in adj[i]) for i in range(6)) for b in B}
def r(b,p):
    k = sum(x*y for x,y in zip(b,p))
    return tuple(x-k*y for x,y in zip(p,delta[b]))
def prod(bs,p):
    for b in reversed(bs):
        p = r(b,p)
    return p
labels = []
for b in B:
    c = tuple(b[i] for i in sigma)
    if b==c:
        labels.append((b,))
    elif b<c:
        assert sum(x*y for x,y in zip(b,delta[c]))==0
        labels.append((b,c))
assert len(B)==36 and Counter(map(len,labels))=={1:12,2:12}
T = np.array([[idx[r(b,p)] for p in P] for b in B])
FT = np.array([[fi[idx[prod(bs,P[g])]] for g in F] for bs in labels])
literal = np.array([[prod(bs,mx[g])==mx[F[h]] for g,h in zip(F,hs)]
                    for bs,hs in zip(labels,FT)])
def ideal(G,seq):
    I = np.zeros(G.shape[1],dtype=bool)
    I[0] = True
    for i in reversed(seq):
        I |= I[G[i]]
    return I
fl = np.array(list(map(len,fw)))
split = np.array([len(bs)==2 for bs in labels])
folded_pairs, e_status, e_defects, allsplit_status = Counter(), Counter(), Counter(), Counter()
original_pairs, survives, lost_others = set(), set(), set()
for top,w in enumerate(F):
    I, IF = ideal(G,ew[w]), ideal(FG,fw[top])
    assert np.array_equal(I[F],IF)
    q = I[T].sum(axis=0)-(len(ew[w])+5)
    fq = IF[FT].sum(axis=0)-(fl[top]+4)
    for x in np.flatnonzero(IF & (fq==0)):
        hs = FT[:,x]
        det = literal[:,x] & IF[hs] & (fl[hs]>fl[x]) & (fq[hs]>0)
        if not det.any():
            continue
        singles, doubles = int((det & ~split).sum()), int((det & split).sum())
        folded_pairs[singles,doubles] += 1
        for j in np.flatnonzero(det & split):
            z = hs[j]
            ex,ez = int(q[F[x]]),int(q[F[z]])
            assert ex>=0 and ez>=0 and F[z] not in T[:,F[x]]
            original_pairs.add((top,x))
            e_defects[ex,ez] += 1
            status = ('positive' if ex else 'zero','positive' if ez else 'zero')
            e_status[status] += 1
            if singles==0:
                allsplit_status[status] += 1
            if ex==0 and ez>0:
                survives.add((top,x,z))
            if ex==0 and ez==0:
                lost_others.add((top,x))
print('Folded zero-bottom pairs by (# positive single, # positive split literal neighbors):',
      sorted(folded_pairs.items()))
print('Folded pairs with a positive split literal detector:',len(original_pairs))
print('Their split detector incidences by unfolded (bottom status, endpoint status):',
      sorted(e_status.items()))
print('Same incidences restricted to pairs whose folded detectors are ALL split:',
      sorted(allsplit_status.items()))
print('Exact unfolded (bottom defect,endpoint defect) multiplicities:',sorted(e_defects.items()))
print('Original positive split detectors with zero E6 bottom and positive E6 endpoint:',
      len(survives))
print('Distinct original pairs with zero E6 bottom and a vanished split defect:',len(lost_others))
```
