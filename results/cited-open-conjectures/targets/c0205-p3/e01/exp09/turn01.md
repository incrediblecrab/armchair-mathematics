```python
from collections import Counter
from functools import lru_cache
from itertools import product
from fractions import Fraction

# A_i=i, B_i=m+i; column subscripts are modulo m.
# Retain a common core of two steps on each rail. Every cut of cost <=2
# after a heavy deletion must already be a cut of this core.
@lru_cache(None)
def rail(m, omitted):
    steps = set(range(1, 4)) - {omitted}
    # Check each directed constraint at its later endpoint, including
    # last-to-first wrap arcs. Keep the labels themselves for backtracking.
    earlier_in = [sum(1 << j for j in range(i) if (i-j) % m in steps)
                  for i in range(m)]
    earlier_out = [sum(1 << j for j in range(i) if (j-i) % m in steps)
                   for i in range(m)]
    states = [(0, 0, 0)]
    for i in range(m):
        bit = 1 << i
        nxt = []
        for L, R, s in states:
            if not R & earlier_out[i]:
                nxt.append((L | bit, R, s))
            if not L & earlier_in[i]:
                nxt.append((L, R | bit, s))
            if s < 2:
                nxt.append((L, R, s+1))
        states = nxt
    return states

def cut_table(m, a, b):
    cuts = [(l | (x << m), r | (y << m))
            for l, r, s in rail(m, a) for x, y, t in rail(m, b)
            if s+t <= 2 and (l or x) and (r or y)]
    left, right = [0]*(2*m), [0]*(2*m)
    for j, (L, R) in enumerate(cuts):
        bit = 1 << j
        for v in range(2*m):
            if L >> v & 1:
                left[v] |= bit
            if R >> v & 1:
                right[v] |= bit
    # Entry uv marks exactly the retained labelings invalidated by u->v.
    bad = [[l & r for r in right] for l in left]
    return cuts, bad, (1 << len(cuts))-1

def words(m):
    # Primitive switch masks, one per rotation; translation by p is an
    # automorphism. Do not equate distinct matching/switch displacements.
    for p in range(1, (m if m <= 6 else 4)+1):
        if m % p:
            continue
        for w in product((0, 1), repeat=p):
            rotations = [w[i:] + w[:i] for i in range(p)]
            if min(rotations) == w and len(set(rotations)) == p and sum(w)*m//p >= 3:
                yield p, w

def vertices(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]

def run():
    overall = None
    for m in (4, 5, 6, 8, 9, 12):
        stats, hist = Counter(), Counter()
        best = None
        for a, b in product((1, 2, 3), repeat=2):
            cuts, bad, universe = cut_table(m, a, b)
            for p, w in words(m):
                I = {i for i in range(m) if w[i % p]}
                for d in range(m):
                    # Exchange the heads of A_i->A_(i+a) and
                    # B_(i+d)->B_(i+d+b) precisely for i in I.
                    base = universe
                    sw = []
                    for i in range(m):
                        j, x, y = (i+d) % m, (i+a) % m, (i+d+b) % m
                        if i not in I:
                            base &= ~(bad[i][x] | bad[m+j][m+y])
                        else:
                            base &= ~bad[m+j][x]
                            if i < p:
                                sw.append((i, m+y))
                            else:
                                base &= ~bad[i][m+y]
                    for c in range(m):
                        if c == (d+b) % m:  # repeats a switched A->B arc
                            continue
                        stats["eligible"] += 1
                        # Add A_i->B_(i+c). Keep one actual occurrence of
                        # each heavy orbit separate; ALL other copies stay.
                        avail = base
                        for i in range(p, m):
                            avail &= ~bad[i][m+(i+c) % m]
                        reps = [(i, m+(i+c) % m) for i in range(p)] + sw
                        pref = [avail]
                        for u, v in reps:
                            pref.append(pref[-1] & ~bad[u][v])
                        if pref[-1]:
                            continue
                        stats["strong3"] += 1
                        suffix = universe
                        witnesses = [0]*len(reps)
                        for j in reversed(range(len(reps))):
                            witnesses[j] = pref[j] & suffix
                            u, v = reps[j]
                            suffix &= ~bad[u][v]
                        M = sum(bool(z) for z in witnesses[:p])
                        H = sum(bool(z) for z in witnesses[p:])
                        hist[M+H, len(reps)] += 1
                        stats["any_matching_critical"] += (M > 0)
                        stats["all_matching_critical"] += (M == p)
                        score = Fraction(M+H, len(reps))
                        param = (m, p, ''.join(map(str,w)), a, b, d, c)
                        if best is None or score > best[0]:
                            best = (score, param, M, H)
                        if overall is None or score > overall[0]:
                            overall = best
                        if M+H == len(reps):
                            print("PASS (m,p,w,a,b,d,c)", param,
                                  "degree pairs (in,out): A=(3,4), B=(4,3)")
                            for e, z in zip(reps, witnesses):
                                L, R = cuts[(z & -z).bit_length()-1]
                                print("arc,L,S,R", e, vertices(L),
                                      vertices(((1 << (2*m))-1) ^ (L|R)), vertices(R))
                            return
        print("m", m, "counts", dict(stats), "best (fraction,param,M,H)", best,
              "histogram (critical orbits,total orbits):count", sorted(hist.items()),
              flush=True)
    print("NO PASS; overall best", overall)

run()
```
