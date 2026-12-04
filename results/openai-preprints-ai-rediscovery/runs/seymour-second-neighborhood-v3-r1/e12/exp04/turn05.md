```python
import itertools
from collections import Counter
import numpy as np

# Four Z/6 layers. Fix the cycle blocks, vary BOTH diagonal pairs of
# the square through all 729 ternary blocks each (absent/forward/reverse).
# Every fixed cycle pair is incomplete and at ternary Hamming distance
# two from parity stability. Each layer has the internal offset +2.
def mask(xs):
    return sum(1 << x for x in xs)

pc = np.array([x.bit_count() for x in range(64)], dtype=np.int16)
conv = np.zeros((64, 64), dtype=np.uint8)
for a, b in itertools.product(range(64), repeat=2):
    conv[a, b] = mask({(u + v) % 6 for u in range(6) if a >> u & 1
                      for v in range(6) if b >> v & 1})

choices = np.array([
    (mask(i for i, t in enumerate(c) if t == 1),
     mask(-i % 6 for i, t in enumerate(c) if t == 2))
    for c in itertools.product(range(3), repeat=6)
], dtype=np.uint8)

def adjdet(m):
    m = m.astype(np.int64)
    adj = np.empty_like(m)
    for i, j in itertools.product(range(4), repeat=2):
        a,b,c = (k for k in range(4) if k != j)
        x,y,z = (k for k in range(4) if k != i)
        adj[:,i,j] = (-1)**(i+j) * (
            m[:,a,x]*(m[:,b,y]*m[:,c,z] - m[:,b,z]*m[:,c,y])
          - m[:,a,y]*(m[:,b,x]*m[:,c,z] - m[:,b,z]*m[:,c,x])
          + m[:,a,z]*(m[:,b,x]*m[:,c,y] - m[:,b,y]*m[:,c,x]))
    return adj, (m[:,0,:] * adj[:,:,0]).sum(axis=1)

def binary_duals(m):
    # Return which targets have a nonempty 0/1 row sum <= 0 in every column.
    todo = np.arange(len(m))
    for k in range(1,8):
        for rows in itertools.combinations(range(7), k):
            if not len(todo):
                break
            sums = m[todo,rows[0],:].copy()
            for row in rows[1:]:
                sums += m[todo,row,:]
            todo = todo[(sums > 0).any(axis=1)]
        if not len(todo):
            break
    ok = np.ones(len(m), dtype=bool)
    ok[todo] = False
    return ok

layers = np.tile(np.arange(4), 2)
par = np.repeat(np.arange(2), 4)
parmask = np.where(par[:,None] == par[None,:], 21, 42).astype(np.uint8)
eye = np.eye(4,dtype=np.int64)
counts = Counter()
samples = {}
for start in range(0, 729**2, 2916):
    ids = np.arange(start, min(start + 2916, 729**2))
    n = len(ids)
    A = np.zeros((n,4,4),dtype=np.uint8)
    for i in range(4):
        j = (i+1)%4
        A[:,i,i] = 4
        A[:,i,j], A[:,j,i] = mask([0,1,2]), mask([1,3])
    for i,j,codes in [(0,2,ids//729),(1,3,ids%729)]:
        A[:,i,j], A[:,j,i] = choices[codes].T

    # Work in the original six offset coordinates even after splitting.
    # A two-step path through fiber h must use its parity in BOTH factors.
    F = A[:,layers[:,None],layers[None,:]] & parmask
    via = [conv[F[:,:,h,None], F[:,None,h,:]] for h in range(8)]
    prefix = [F]
    for v in via:
        prefix.append(prefix[-1] | v)
    suffix = [None]*9
    suffix[8] = np.zeros_like(F)
    for h in reversed(range(8)):
        suffix[h] = via[h] | suffix[h+1]
    direct_twice = 2*pc[F]
    H = direct_twice - pc[prefix[8]]
    E,O = H[:,:4,:4],H[:,:4,4:]
    assert np.array_equal(E,H[:,4:,4:]) and np.array_equal(O,H[:,4:,:4])
    P,D = E+O,E-O
    ap,dp = adjdet(P)
    ad,dd = adjdet(D)
    assert np.array_equal(P@ap,dp[:,None,None]*eye)
    assert np.array_equal(D@ad,dd[:,None,None]*eye)
    U = ap*np.sign(dp)[:,None,None]
    invertible = (dp != 0) & (dd != 0)
    violation = U*abs(dd)[:,None,None] < abs(ad)*abs(dp)[:,None,None]
    fail = ~invertible | violation.any(axis=(1,2))
    counts['templates'] += n
    counts['both modes singular'] += int(((dp==0)&(dd==0)).sum())
    counts['only plus singular'] += int(((dp==0)&(dd!=0)).sum())
    counts['only minus singular'] += int(((dp!=0)&(dd==0)).sum())
    counts['invertible, dominance fails'] += int((invertible & fail).sum())
    counts['invertible, dominance passes'] += int((~fail).sum())
    counts['failure at a nonnegative U entry, both invertible'] += int(
        (invertible & (violation & (U>=0)).any(axis=(1,2))).sum())

    # Don't count a failed inverse test as exclusion. Check all possible
    # one-fiber deletions separately; translation by +1 exchanges parities.
    oks = []
    for h in range(4):
        keep = np.arange(8) != h
        smaller = (direct_twice - pc[prefix[h] | suffix[h+1]])[:,keep,:][:,:,keep]
        oks.append(binary_duals(smaller))
    allok = np.logical_and.reduce(oks)
    counts['individually certified deletion targets'] += sum(int(s.sum()) for s in oks)
    counts['excluded by failed parity test AND four deletion certificates'] += int(
        (fail & allok).sum())

    for key,sel in [('unresolved',~(fail & allok)),
                    ('singular minus only',(dp!=0)&(dd==0)&allok),
                    ('dominance witness',invertible & (violation & (U>=0)).any(axis=(1,2)) & allok)]:
        if key not in samples and sel.any():
            t = np.flatnonzero(sel)[0]
            samples[key] = (int(ids[t]//729),int(ids[t]%729),
                            E[t].tolist(),O[t].tolist(),int(dp[t]),int(dd[t]),
                            [bool(s[t]) for s in oks])

print(dict(counts))
print(samples)
```
