```python
import math
import random
import time
from collections import Counter
from functools import lru_cache

import numpy as np
from scipy.optimize import linear_sum_assignment

starts = {
    (16, 3): (15,23,71,39,155,312,636,1136,3040,9152,23680,40192,61952,58368,61440,59392),
    (18, 4): (31,47,79,143,271,567,2292,1528,5104,16160,32320,48256,241920,246272,256-256+246784,247808,253952,249856),
}

def search(n, k, start, budget):
    clock = time.monotonic
    begin = clock()
    rng = random.Random(90131+n)
    ix = np.arange(n)
    bits = 1 << ix
    full = (1 << n)-1
    target = n-k
    size = [1]
    for i in range(n):
        size = [a | (b << (1 << i)) for a,b in zip(size+[0], [0]+size)]
    domain = sum(size[2:target])
    sizeplanes = [sum(w for s,w in enumerate(size) if s >> t & 1)
                  for t in range(5)]

    @lru_cache(maxsize=1024)
    def missing(col):
        z, unused = 1, full ^ col
        while unused:
            b = unused & -unused
            z |= z << b
            unused ^= b
        return z

    def assess(B):
        a = (np.array(B)[:,None] & bits) != 0
        dr, dc = a.sum(axis=1), a.sum(axis=0)
        if min(dr.min(),dc.min()) < k+1:
            return None
        sr, sc = dr > k+1, dc > k+1
        if sr.sum()+sc.sum() < n:
            return None
        allowed = a & (sr[:,None] | sc)
        _, m0 = linear_sum_assignment(~allowed)
        if not allowed[ix,m0].all():
            return None
        C = tuple((bits @ a).tolist())
        Z = [missing(c) for c in C]

        # In every subset position count |U| plus its number of missing
        # columns. Carry-save addition sums many bitsets without a subset loop.
        level = list(Z)
        carry = 0
        planes = []
        for s in sizeplanes:
            level.extend((s, carry))
            nxt = []
            while len(level) >= 3:
                x,y,z = level.pop(),level.pop(),level.pop()
                h = x ^ y
                level.append(h ^ z)
                nxt.append((x & y) | (h & z))
            if len(level) == 2:
                x,y = level
                planes.append(x ^ y)
                carry = x & y
            else:
                planes.append(level[0])
                carry = 0
            level = nxt

        eq = domain
        for t in range(4,-1,-1):
            p = planes[t]
            if target >> t & 1:
                eq &= p
            else:
                if eq & p:
                    return None
                eq &= ~p
        # Singletons and sets of size n-k were handled by the degree tests.
        slackrows = int(bits @ sr)
        F = [0]*n
        heavy = 0
        for j in np.flatnonzero(sc).tolist():
            candidates = C[j] & slackrows
            heavy += candidates.bit_count()
            while candidates:
                b = candidates & -candidates
                if not eq & (Z[j] << b):
                    F[b.bit_length()-1] |= 1 << j
                candidates ^= b
        fa = (np.array(F)[:,None] & bits) != 0
        _, m = linear_sum_assignment(np.where(allowed, ~fa, n+1))
        assert allowed[ix,m].all()
        f = sum(x.bit_count() for x in F)
        hit = int(fa[ix,m].sum())
        return (f-hit, f, hit, heavy-f, tuple(F), tuple(m.tolist()), int(dr.sum()))

    def select(mask):
        # Choosing rows separately is intentional: it avoids overweighting stars.
        js = [i for i in range(n) if mask >> i & 1]
        return rng.choice(js)

    def mutate(B, obj):
        T = list(B)
        op = rng.randrange(100)
        i,j = rng.randrange(n),rng.randrange(n)
        if op < 34:                         # Replace one incidence on a line.
            tr = rng.getrandbits(1)
            if tr:
                col = sum(1 << r for r in range(n) if T[r] >> j & 1)
                if col in (0,full):
                    return
                r,s = select(col),select(full ^ col)
                T[r] ^= 1 << j
                T[s] ^= 1 << j
            else:
                if T[i] in (0,full):
                    return
                T[i] ^= (1 << select(T[i])) | (1 << select(full ^ T[i]))
        elif op < 67:                       # Switch; all line degrees preserved.
            r = rng.randrange(n)
            x,y = T[i] & ~T[r],T[r] & ~T[i]
            if not x or not y:
                return
            flip = (1 << select(x)) | (1 << select(y))
            T[i] ^= flip
            T[r] ^= flip
        elif op < 80:                       # Add or delete one entry.
            if op < 74:
                if T[i] == full:
                    return
                T[i] |= 1 << select(full ^ T[i])
            else:
                rows = [r for r,z in enumerate(obj[4]) if z]
                if not rows:
                    return
                r = rng.choice(rows)
                T[r] ^= 1 << select(obj[4][r])
        else:                               # Relocate a removable entry.
            rows = [r for r,z in enumerate(obj[4]) if z]
            if not rows or T[i] == full:
                return
            r = rng.choice(rows)
            c = select(obj[4][r])
            j = select(full ^ T[i])
            T[r] ^= 1 << c
            T[i] |= 1 << j
        T = tuple(T)
        if T != B:
            return T

    base = assess(start)
    assert base and base[0] == {16:12,18:14}[n], base
    best, incumbent = base,start
    archive = [(start,base)]
    proposals = feasible = accepted = epochs = 0
    epochmins = Counter()
    while clock()-begin < budget and best[0]:
        B,obj = (incumbent,best) if epochs%3 != 2 else rng.choice(archive)
        temp0 = (0.32,0.65,1.15)[epochs%3]
        emin = obj[0]
        for t in range(2100):
            if t%64 == 0 and clock()-begin >= budget:
                break
            X = mutate(B,obj)
            if X is None:
                continue
            proposals += 1
            q = assess(X)
            if q is None:
                continue
            feasible += 1
            emin = min(emin,q[0])
            if (q[0],-q[3],q[6]) < (best[0],-best[3],best[6]):
                best,incumbent = q,X
                if not q[0]:
                    break
            delta = q[0]-obj[0] - 0.09*(q[3]-obj[3]) + 0.035*(q[6]-obj[6])
            temp = temp0*(1-0.8*t/2100)
            if delta <= 0 or rng.random() < math.exp(-delta/temp):
                accepted += 1
                B,obj = X,q
        archive.append((B,obj))
        archive = sorted(archive,key=lambda z:(z[1][0],-z[1][3]))[:12]
        epochmins[emin] += 1
        epochs += 1
    print("n,k",n,k,"proposals, feasible visits, accepted, epochs",
          proposals,feasible,accepted,epochs)
    print("epoch minimum histogram",sorted(epochmins.items()))
    print("best defect, |F|, maximum matched F, essential slack-slack, total entries:",
          *best[:4],best[6])
    print("B",incumbent,"\nM",best[5],"\nF",best[4],flush=True)
    return best[0]

for (n,k),B in starts.items():
    if search(n,k,B,111) == 0:
        break
```
