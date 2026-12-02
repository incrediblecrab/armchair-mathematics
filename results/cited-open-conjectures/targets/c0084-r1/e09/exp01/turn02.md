```python
import numpy as np
from sympy import Matrix
from collections import Counter

A = 2*np.eye(8, dtype=np.int64)
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
I, J = [1,2,4], [0,3,5,6,7]
eye = np.eye(8, dtype=np.int64)
weights = np.array(Matrix(A.tolist()).inv().tolist(), dtype=np.int64)
assert np.array_equal(weights @ A, eye)
U, rho = weights[I], weights.sum(axis=0)

roots = set(map(tuple,eye))
queue = list(roots)
for v in queue:
    v = np.array(v)
    for s in np.flatnonzero(v @ A == -1):
        p = tuple(v+eye[s])
        if p not in roots:
            roots.add(p)
            queue.append(p)
R = np.array(sorted(roots))
H = R @ A
D = H @ R.T
P = np.concatenate((R,-R))
idx = {tuple(p):i for i,p in enumerate(P)}
act = np.array([[idx[tuple(q)] for q in P-(P@h)[:,None]*r]
                for r,h in zip(R,H)], dtype=np.uint8)
simp = np.array([idx[tuple(v)] for v in eye], dtype=np.uint8)
assert len(R)==120

# ref[t,k] = t omega_{I[k]}, in simple-root coordinates.
ref = U[None,:,:] - R[:,I,None]*R[:,None,:]
single_images = [set(map(tuple,ref[:,k])) for k in range(3)]
def gram(i,j):
    b, c = R[:,i,None], R[None,:,j]
    return (b>0)&(c>0)&(D!=2)&(b*c*D==b*R[:,j,None]+c*R[None,:,i])
p,q,r = I
triples = np.argwhere(gram(p,q)[:,:,None] & gram(p,r)[:,None,:] & gram(q,r)[None,:,:])

# Each group element is encoded faithfully by its eight signed simple-root images.
starts = {}
for b in triples:
    F = ref[b,np.arange(3)].copy()
    C = F.copy()
    word = []
    while np.any(neg := (C.sum(axis=0) @ A < 0)):
        s = int(neg.argmax())
        C[:,s] -= C @ A[:,s]
        word.append(s)
        assert len(word)<=120
    if not np.array_equal(C,U):
        continue
    g = simp.copy()
    for s in reversed(word):
        g = act[simp[s],g]
    assert (g[J]<120).all() and np.array_equal(U @ P[g],F)
    assert g.tobytes() not in starts
    starts[g.tobytes()] = ''.join(str(s+1) for s in word)

# Independently visit every full-group b in the union of [s2 s3 s5,a].
# From b, descend on every reflection with b^{-1} beta negative, retaining
# s_beta b iff it still contains all three commuting simples in its support.
# Reversing by w0 gives exactly the union of the requested [x,w] intervals.
queue = list(starts)
owner = {g:g for g in queue}
degrees, max_degrees, start_lengths, details = Counter(), Counter(), Counter(), Counter()
sample_blocked = sample_positive = None
deepest = max(starts,key=lambda g:(len(starts[g]),starts[g]))
for key in queue:
    g = np.frombuffer(key,dtype=np.uint8)
    F = U @ P[g]
    assert (F!=U).any(axis=1).all()
    # Directly count labels t for which every t b omega_i differs from omega_i.
    fails = (ref==F[None,:,:]).all(axis=2)
    inside = ~fails.any(axis=1)
    degree = int(inside.sum())
    degrees[degree] += 1
    minimal = bool((g[J]<120).all())
    if minimal:
        max_degrees[degree] += 1
    down = H @ (rho @ P[g]) < 0
    L = int(down.sum())
    if degree>117 and sample_positive is None:
        sample_positive = (starts[owner[key]],P[g].tolist(),120-L,degree)
    if key in starts:
        assert degree==117 and len(starts[key])==L
        start_lengths[120-L] += 1
        maximal = (act[:,g[J]]<120).all(axis=1)
        joint_up = down & inside
        details["ordinary upward edges at zero starts"] += int(joint_up.sum())
        details["maximal upward edges at zero starts"] += int((joint_up & maximal).sum())
        # A single-cut detector has degree 120 rather than 119: its flag
        # is not in the set of 120 reflected images of the fundamental weight.
        Y = F[None,:,:] - (H @ F.T)[:,:,None]*R[:,None,:]
        pos = np.array([[tuple(y[k]) not in single_images[k] for k in range(3)] for y in Y])
        single = pos & down[:,None]
        sm = single & maximal[:,None]
        blocked = sm & ~inside[:,None]
        details["single-cut positive upward (start,label,cut) incidences"] += int(single.sum())
        details["single-cut positive upward maximal incidences"] += int(sm.sum())
        details["ordinary single-cut incidences blocked by other cuts"] += int((single & ~inside[:,None]).sum())
        details["maximal single-cut incidences blocked by other cuts"] += int(blocked.sum())
        details["starts with a blocked maximal single-cut detector"] += int(blocked.any())
        if blocked.any() and sample_blocked is None:
            t,k = np.argwhere(blocked)[0]
            sample_blocked = (starts[key],I[k]+1,R[t].tolist(),[I[j]+1 for j in np.flatnonzero(fails[t])])
    for u in act[np.flatnonzero(down & inside)[:,None],g]:
        k = u.tobytes()
        if k not in owner:
            owner[k] = owner[key]
            queue.append(k)

print("Gram triples; distinct zero starts:",len(triples),len(starts))
print("zero starts by length of x:",sorted(start_lengths.items()))
print("distinct full interval-union vertices by degree:",sorted(degrees.items()))
print("distinct J-maximal interval-union vertices by degree:",sorted(max_degrees.items()))
print("edge and blocking counts:",dict(details))
print("example with largest gap: a_word, length(x), gap =",starts[deepest],120-len(starts[deepest]),len(starts[deepest])-3)
print("blocked example (a_word, active cut, left root, failed cuts):",sample_blocked)
print("positive example (a_word at start, b simple-root images, length(w0 b), degree):",sample_positive)
```
