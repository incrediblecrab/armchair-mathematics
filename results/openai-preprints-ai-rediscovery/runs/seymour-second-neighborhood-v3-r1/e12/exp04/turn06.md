```python
import itertools
from collections import Counter
import numpy as np

# Keep the four cycle blocks from turn 5, but leave ALL eight internal
# ternary decisions free. Each chord assignment now represents 3^8 graphs.
def mask(xs):
    return sum(1 << x for x in set(xs))

pc = np.array([a.bit_count() for a in range(64)], dtype=np.int16)
conv = np.array([
    [mask((x+y) % 6 for x in range(6) if a >> x & 1
                     for y in range(6) if b >> y & 1)
     for b in range(64)] for a in range(64)], dtype=np.uint8)
choices = np.array([
    (mask(i for i,t in enumerate(c) if t == 1),
     mask(-i % 6 for i,t in enumerate(c) if t == 2))
    for c in itertools.product(range(3), repeat=6)], dtype=np.uint8)
layers = np.tile(np.arange(4), 2)
par = np.repeat(np.arange(2), 4)
parmask = np.where(par[:,None] == par[None,:], 21, 42).astype(np.uint8)
same = layers[:,None] == layers[None,:]

def subsets(n):
    return [s for k in range(1,n+1) for s in itertools.combinations(range(n),k)]

def first_dual(m):
    # Return one 0/1 LEFT certificate per matrix, or 0 if none exists.
    ans = np.zeros(len(m), dtype=np.int16)
    todo = np.arange(len(m))
    for s in subsets(m.shape[1]):
        if not len(todo):
            break
        t = m[todo,s[0],:].copy()
        for i in s[1:]:
            t += m[todo,i,:]
        ok = (t <= 0).all(axis=1)
        ans[todo[ok]] = mask(s)
        todo = todo[~ok]
    return ans

def flip(s):
    return tuple(sorted((i+4)%8 for i in s))

# Only one of S and S+1 (the global parity flip) is needed.
rays = [s for s in subsets(8) if s <= flip(s) and s != flip(s)]
counts = Counter()
hist = Counter()
examples = {}
for start in range(0, 729**2, 2916):
    ids = np.arange(start, min(start+2916,729**2))
    n = len(ids)
    A = np.zeros((n,4,4),dtype=np.uint8)
    for i in range(4):
        j = (i+1)%4
        A[:,i,j], A[:,j,i] = mask([0,1,2]),mask([1,3])
    for i,j,c in [(0,2,ids//729),(1,3,ids%729)]:
        A[:,i,j], A[:,j,i] = choices[c].T
    F = A[:,layers[:,None],layers[None,:]] & parmask
    via = [conv[F[:,:,h,None],F[:,None,h,:]] for h in range(8)]
    pre = [F]
    for v in via:
        pre.append(pre[-1] | v)
    suf = [None]*9
    suf[8] = np.zeros_like(F)
    for h in reversed(range(8)):
        suf[h] = via[h] | suf[h+1]

    # True signed block = 2*#direct - #reached. At most one extra
    # direct offset in each same-layer parity block: the even choice
    # is 2 versus 4, the odd choice is 1 versus 5, and 0,3 are illegal.
    # All paths counted in pre/suf use fixed arcs, so remain present.
    upper_direct = 2*(pc[F] + same.astype(np.int16))
    H = upper_direct - pc[pre[8]]
    E,O = H[:,:4,:4],H[:,:4,4:]
    assert np.array_equal(E,H[:,4:,4:]) and np.array_equal(O,H[:,4:,:4])
    P = E+O
    ordinary_left = first_dual(P)
    ordinary_right = first_dual(P.transpose(0,2,1))
    dels = np.zeros((n,4),dtype=np.int16)
    for h in range(4):
        keep = np.arange(8) != h
        smaller = (upper_direct-pc[pre[h] | suf[h+1]])[:,keep,:][:,:,keep]
        dels[:,h] = first_dual(smaller)

    # For exact H' <= H, H[:,S]1 <= 0 implies H'(-1_S) >= 0.
    # A hypothetical strict w reaches a boundary by subtracting
    # min(w[j]: j in S) on S. Require a separately certified deletion
    # for EVERY possible minimizing j, not just some j in S.
    ray = np.zeros(n,dtype=np.int16)
    todo = np.arange(n)
    for s in rays:
        if not len(todo):
            break
        allowed = (dels[todo][:,sorted({i%4 for i in s})] != 0).all(axis=1)
        cand = todo[allowed]
        if not len(cand):
            continue
        t = H[cand,:,s[0]].copy()
        for j in s[1:]:
            t += H[cand,:,j]
        ok = (t<=0).all(axis=1)
        picked = cand[ok]
        ray[picked] = mask(s)
        hist[len(s)] += len(picked)
        todo = todo[ray[todo] == 0]

    counts['chord assignments'] += n
    counts['ordinary binary left certificates'] += np.count_nonzero(ordinary_left)
    counts['ordinary binary right rays'] += np.count_nonzero(ordinary_right)
    counts['all four deletions certified'] += np.count_nonzero((dels!=0).all(axis=1))
    counts['asymmetric ray with its deletions certified'] += np.count_nonzero(ray)
    counts['asymmetric descent, no ordinary binary left certificate'] += np.count_nonzero(
        (ray!=0)&(ordinary_left==0))
    counts['asymmetric descent, no ordinary binary right ray'] += np.count_nonzero(
        (ray!=0)&(ordinary_right==0))
    counts['asymmetric descent, neither ordinary binary test'] += np.count_nonzero(
        (ray!=0)&(ordinary_right==0)&(ordinary_left==0))
    counts['uncertified by either ordinary left or asymmetric descent'] += np.count_nonzero(
        (ray==0)&(ordinary_left==0))
    for name,pred in [
        ('neither ordinary binary test',(ray!=0)&(ordinary_right==0)&(ordinary_left==0)),
        ('no ordinary binary left',(ray!=0)&(ordinary_left==0)),
        ('unresolved',(ray==0)&(ordinary_left==0))]:
        if name not in examples and pred.any():
            u = np.flatnonzero(pred)[0]
            examples[name] = dict(chords=divmod(int(ids[u]),729),E=E[u].tolist(),
                                  O=O[u].tolist(),ray=int(ray[u]),deletions=dels[u].tolist())
print({k:int(v) for k,v in counts.items()})
print("ray sizes:",dict(hist))
print("exact assignments certified by asymmetric descent:",
      int(counts['asymmetric ray with its deletions certified'])*3**8,"of",3**20)
print(examples)
```
