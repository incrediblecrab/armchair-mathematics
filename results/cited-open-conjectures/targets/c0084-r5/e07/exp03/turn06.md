```python
from collections import Counter
import numpy as np

I = np.eye(8, dtype=np.int32)
A = 2*I.copy()
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
J = range(1,7)
def key(v): return tuple(map(int,v))
def act(v,r): return v-(v@r)*(A@r)
def peel(v):
    v = v.copy(); word = []
    while np.any(v<0):
        k = int(np.flatnonzero(v<0)[0])
        word.append(k); v -= v[k]*A[k]
    return v,word
def apply(word,v):
    for k in reversed(word): v = v-v[k]*A[k]
    return v
roots = list(map(key,I)); seen = set(roots)
for r in roots:
    for k,d in enumerate(A@r):
        if d<0:
            s = key(np.array(r)-d*I[k])
            if s not in seen: roots.append(s); seen.add(s)
R = np.array(roots)
rho = np.ones(8,dtype=np.int32)
lam = I[0]+I[7]
def in_interval(word):
    # w0 reverses Bruhat order. Test s1*s8 <= word by the subword criterion.
    return 0 in word and 7 in word
def test_regular(p):
    dom,ks = peel(p)
    assert np.array_equal(dom,rho)
    return in_interval(ks)
def missed(p):
    return [key(r) for r in R if not test_regular(act(p,r))]
def right_desc(word):
    V = I.copy()  # rows are images of simple roots in the simple-root basis
    for k in reversed(word): V[:,k] -= V@A[k]
    return [k+1 for k,v in enumerate(V) if np.all(v<=0)]
def orbit1(f):
    return {key(act(f,r)):key(r) for r in R if not np.array_equal(act(f,r),f)}
ef,eg = orbit1(I[0]),orbit1(I[7])
def quickq(f,g):
    if np.array_equal(f,I[0]) or np.array_equal(g,I[7]): return -1
    return 2-len({e for e in (ef.get(key(f)),eg.get(key(g))) if e is not None})

# Find the unique base of the second decisive class whose nearest positive
# root has height six. Then check it afresh using only full-group words.
flags = [(-1,0,0,0,0,0,3,-3)]; seen = set(flags)
for v in flags:
    for k in J:
        z = key(act(np.array(v),I[k]))
        if z not in seen: flags.append(z); seen.add(z)
hits = []
for v in flags:
    dom,ks = peel(np.array(v)); assert np.array_equal(dom,lam)
    f,g,p = [apply(ks,z) for z in (I[0],I[7],rho)]
    hs = [int(sum(r)) for r in R if p@r<0 and quickq(act(f,r),act(g,r))>0]
    if hs and min(hs)==6: hits.append((ks,f,g,p))
assert len(hits)==1
ks,f,g,p = hits[0]
print("E8 u reduced word",tuple(k+1 for k in ks),"length x",120-len(ks),
      "D_R(u)",right_desc(ks),"f,g escapes",ef[key(f)],eg[key(g)])
print("direct full-group escapes at x",missed(p))
degree_hist = Counter(); eligible = []
for r in R:
    p1 = act(p,r)
    dom,k1 = peel(p1)
    if len(k1)>=len(ks) or not in_interval(k1): continue
    bad = missed(p1)
    degree_hist[120-len(bad)] += 1
    if not (set(right_desc(k1)) & set(range(2,8))):
        eligible.append(dict(root=key(r),length=120-len(k1),degree=120-len(bad),
                             escapes=bad,right_descents_of_tu=right_desc(k1)))
print("actual upward degrees",dict(degree_hist),"actual eligible list",eligible)
assert degree_hist=={119:32} and len(eligible)==1
assert eligible[0]["length"]==121-len(ks) and sum(eligible[0]["root"])==6
```
