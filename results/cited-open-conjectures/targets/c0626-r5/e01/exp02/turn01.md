```python
import itertools
import math
import numpy as np

V = np.array(list(itertools.product(range(3), repeat=4)), dtype=int)
w = np.array([27, 9, 3, 1])
add = ((V[:, None] + V[None, :]) % 3) @ w
mul = (np.arange(3)[:, None, None] * V[None, :, :] % 3) @ w
u, v = np.indices((81, 81)).reshape(2, -1)
pair = np.array([add[mul[a, u], mul[b, v]] for a, b in
                 itertools.product(range(3), repeat=2)])
ALL = (1 << 81) - 1

def mask(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")

def direct_certificate(m, B, h):
    r = sum(m)
    D = 2*r + 1
    block = np.repeat(np.arange(4), m)
    E = np.eye(4, dtype=int)[block]
    e = np.eye(r, dtype=int)
    f = (-e + (E @ B)[:, block].T) % 3
    mark = E @ h % 3
    dp = np.zeros((D+1,) + (3,)*r, dtype=np.int64)
    dp[(0,)*(r+1)] = 1
    for g in np.repeat(np.concatenate([e, f]), 2, axis=0):
        dp[1:] += np.roll(dp[:-1], tuple(g), axis=tuple(range(1, r+1)))
    return int(dp[(D,) + (0,)*r]), int(dp[(D-1,) + tuple(-mark % 3)])

def search(m):
    r, D = sum(m), 2*sum(m)+1
    # Block options from the actual numbers x,y of selected e,f copies.
    options = {}
    for n in set(m):
        for d in range(3):
            reach = {(0, 0)}
            for _ in range(n):
                reach = {((s+y) % 3, L+x+y) for s, L in reach
                         for y in range(3) for x in [(y-d) % 3]}
            for s in range(3):
                options[n, s, d] = [L for t,L in reach if t == s]
    hit = np.zeros((2,81,81), dtype=bool)
    for s, sv in enumerate(V):
        for d, dv in enumerate(V):
            lengths = 1
            for n, t, b in zip(m, sv, dv):
                nxt = 0
                for L in options[n, t, b]:
                    nxt |= lengths << L
                lengths = nxt
            for z in range(2):
                hit[z,s,d] = bool((lengths >> (D-z)) & 1)

    C = np.array(m)
    # A nonzero s with C B s = s disqualifies B as a basis perturbation.
    sing = (np.arange(81)[:,None] == ((V*C % 3) @ w)[None,:])
    sing[0] = False
    reject = sing | hit[0]
    cheap = (np.arange(81)[:,None] == (((1-V)*C % 3) @ w)[None,:])
    assert not np.any(cheap & ~hit[1])
    cheap_pass = [[ALL ^ mask(cheap[s, add[b]]) for b in range(81)] for s in range(81)]
    full_pass = [[ALL ^ mask(hit[1,s,add[b]]) for b in range(81)] for s in range(81)]

    left = np.flatnonzero(~np.any(np.array([reject[9*i, pair[i]] for i in range(1,9)]), axis=0))
    right = np.flatnonzero(~np.any(np.array([reject[i, pair[i]] for i in range(1,9)]), axis=0))
    mixed = sorted((s for s in range(81) if s//9 and s%9),
                   key=lambda s: -int(reject[s].sum()))
    order = sorted(range(81), key=lambda s: -int(hit[1,s].sum()))
    no_unmarked = after_cheap = failures = 0
    first = None
    ids = np.arange(81)
    batch = max(1, 50000 // max(1,len(right)))
    for start in range(0,len(left),batch):
        chunk = left[start:start+batch]
        p, q = np.repeat(chunk,len(right)), np.tile(right,len(chunk))
        for s in mixed:
            if not len(p):
                break
            ok = ~reject[s, add[pair[s//9,p],pair[s%9,q]]]
            p,q = p[ok], q[ok]
        no_unmarked += len(p)
        for i,j in zip(p,q):
            Bs = add[pair[ids//9,i], pair[ids%9,j]].tolist()
            marks = ALL
            for s,b in enumerate(Bs):
                marks &= cheap_pass[s][b]
                if not marks:
                    break
            after_cheap += marks.bit_count()
            for s in order:
                if not marks:
                    break
                marks &= full_pass[s][Bs[s]]
            failures += marks.bit_count()
            if marks and first is None:
                B = V[[i//81,i%81,j//81,j%81]].T
                h = V[(marks & -marks).bit_length()-1]
                first = (B.tolist(), h.tolist(), direct_certificate(m,B,h))
    t = sum(n % 3 != 0 for n in m)
    admissible = 3**(16-t*t) * math.prod(3**t-3**i for i in range(t))
    print(dict(m=m, D=D, admissible_B=admissible, B_without_unmarked=no_unmarked,
               marked_candidates_after_cheap=after_cheap,
               counterexample_parameters=failures, first_B_h_Nunmarked_Nmarked=first),
          flush=True)

for m in [(1,1,1,4), (1,1,2,3), (1,2,2,2)]:
    search(m)
```
