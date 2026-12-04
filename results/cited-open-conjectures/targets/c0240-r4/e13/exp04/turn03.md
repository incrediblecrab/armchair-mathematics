```python
from collections import Counter
from fractions import Fraction as F

def bound(k, delta, h):
    # A model for the retained shifts. Take s large to avoid imposing
    # any shift-label equalities except 3s = delta mod n.
    s = 10*k + 100
    n = 3*s - delta
    D = [a+i for a,L in zip((0,s,2*s),(k+2,k+1,k)) for i in range(L)]
    d, V = len(D), 1 << len(D)
    overlap = Counter((x-y) % n for x in D for y in D)
    R = sorted(t for t,v in overlap.items() if d-v <= h)
    r = len(R)
    idx = {t:i for i,t in enumerate(R)}
    A = set(D)
    wt = Counter({(1<<r)-1:1})
    for x in D:
        p = sum(1<<i for i,t in enumerate(R) if (x-t)%n in A)
        nxt = wt.copy()
        for q,w in wt.items():
            nxt[q&p] += w
        wt = nxt
    assert sum(wt.values()) == V and all(q&1 for q in wt)

    # E bounds the expected number of omitted witnesses of a NONEMPTY
    # uniform subhole of a block (empty counted as zero, no conditioning).
    # At loss l<k all three runs are matched in a cyclic permutation.
    # Identity alignment gives at most two shifts at a given positive l.
    # In forward alignment write t=s+e. Two run offsets are e, the
    # third e+3s-n. Loss on a matched source of length L against target
    # T at offset u is max(0,u)+max(0,L-T-u). For e outside [-2,2]
    # the two common terms have slope both +1 or both -1, the third
    # has slopes in [-1,1]. Thus at most 5+2 choices at any loss.
    # Reverse alignment gives another 7. Positive overlaps at loss
    # >=k occur only in D-D, of size <=5(2k+3).
    E = F(16, 1<<h) + F(5*(2*k+3), 1<<k)

    # Good = its true mask lies in t+R for SOME witness t. Its mask
    # then occurs in wt. In ANY containing block, a bad nonempty hole
    # has an omitted witness, so bad mass per block is <= E.
    levels = {}
    for q,w in wt.items():
        levels.setdefault(q.bit_count(), []).append((q,w))
    eligible = {j:[p for l,row in levels.items() if l>=j for p in row]
                for j in range(3,r+1)}
    mass = {j:sum(w for q,w in row) for j,row in eligible.items()}
    good_bounds = {}
    cache = {}
    for j,row in levels.items():
        if j<3:
            continue
        peak = 0
        for p,_ in row:
            shifts = [t for i,t in enumerate(R) if p>>i&1]
            u = mass[j]
            for a,t in enumerate(shifts[1:],1):
                prev = [(z-t)%n for z in shifts[:a]]
                f = sum(1<<idx[z] for z in prev if z in idx)
                if (j,f) not in cache:
                    cache[j,f] = sum(w for q,w in eligible[j] if not q&f)
                u += cache[j,f]
            peak = max(peak,u)
        # Holes with >=j true but <j retained witnesses cost <=jE
        # across these j blocks. Ignoring incidental modular equalities
        # among forbidden shifts can only increase the counted mass.
        good_bounds[j] = F(peak,V) + j*E

    # For minimum m>r, at least m-r omitted witnesses occur in every
    # containing block. Charge over the m blocks of a minimum anchor.
    best, cause = (r+1)*E, ("m>r",r)
    for m in range(3,r+1):
        coarse = m*(F(mass[m],V)+E)
        split = m*E + max((z for j,z in good_bounds.items() if j>=m),
                          default=F(0))
        v = min(coarse,split)
        if v>best:
            best,cause = v,(m,"coarse" if coarse<=split else "good/bad",r)
    return best,cause

# If loss<=h<k, each of the three run offsets has |u|<=h+2.
# Forward or reverse alignments therefore require |3s-n|<=2(h+2);
# no other multiple of n can be that near 3s under the gap conditions.
# Outside that range R is horizontal only. For k>=2h+1 all retained
# exclusions are in the first or last h points of each run, so their
# normalized mask weights are unchanged as k grows; E's last term
# decreases. The last row thus bounds the entire remaining tail.
H = 12
for k in range(9,2*H+2):
    h = min(k-1,H)
    vals = [(bound(k,delta,h),delta)
            for delta in range(-2*(h+2),2*(h+2)+2)]
    (v,cause),delta = max(vals,key=lambda a:a[0][0])
    failed = [z for ((u,_),z) in vals if u>=1]
    print("k",k if k!=2*H+1 else f">={k}","h",h,"worst",v,
          "delta",delta,"cause",cause,"unresolved_deltas",failed,flush=True)
```
