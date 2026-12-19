```python
from itertools import combinations
from math import comb

# A = {0,1,2}; vertex 3 in a shore partition denotes v, not w.
A = range(3)
pairs = list(combinations(A, 2))
pc = int.bit_count

def partitions(xs):
    if not xs:
        yield ()
        return
    u, *rest = xs
    for p in partitions(rest):
        yield ((u,),) + p
        for i in range(len(p)):
            yield p[:i] + ((u,) + p[i],) + p[i+1:]

def templates():
    for J in range(8):
        Z = [3] + [a for a in A if J >> a & 1]
        for p in partitions(Z):
            if any(len(s) % 2 == 0 for s in p):
                continue
            t = len(p) - 1
            L = 12 - t - len(Z)  # w's odd shore, including any absorbed even components
            if L < 1 or L % 2 == 0:
                continue
            if any(L - int(u == 3) + len(Z) - len(s) > 9 for s in p for u in s):
                continue
            cross = [(u, z) for i, s in enumerate(p) for r in p[i+1:]
                     for u in s for z in r]
            yield J, t, L, p, cross

T = list(templates())
print("Degree-feasible (|J|, barrier, w-shore, v-shore, other shore sizes):",
      sorted({(pc(J), t, L, next(len(s) for s in p if 3 in s),
               tuple(sorted(len(s) for s in p if 3 not in s))) for J,t,L,p,_ in T}))

def profiles(caps):
    order = (7, 3, 5, 6, 1, 2, 4)
    n = [0]*8
    def visit(i, left, cap):
        if i == len(order):
            n[0] = left
            yield tuple(n)
            return
        m = order[i]
        bits = [a for a in A if m >> a & 1]
        for h in range(1 + min([left] + [cap[a] for a in bits])):
            n[m] = h
            new = list(cap)
            for a in bits:
                new[a] -= h
            yield from visit(i+1, left-h, new)
    yield from visit(0, 22, caps)

labelled = [0, 0, 0]
for eA in range(4):
    # All choices of eA edges on three labelled vertices are isomorphic.
    h = [0]*3
    for a,b in pairs[:eA]:
        h[a] |= 1 << b
        h[b] |= 1 << a
    rules = [[] for _ in range(8)]
    for x in range(8):  # H-neighborhood of v in A
        rows = [h[a] | (((x >> a) & 1) << 3) for a in A] + [x]
        for J,t,L,p,cross in T:
            if any(not (rows[u] >> z & 1) for u,z in cross):
                continue
            available_A = sum(1 for a in A if not (J >> a & 1)
                              and x >> a & 1 and h[a] & J == J)
            need = max(0, L-1-available_A)  # outside vertices that v must see in H
            if pc(x) + need > 9:
                continue
            if pc(x) <= 1:
                assert pc(J) == 2 and L == 9 and t == 0
            rules[x].append((J, need + int(x & J == J), L))

    counts = [0, 0, 0]
    examples = []
    min_joint_peak = None
    for n in profiles([8-pc(row) for row in h]):
        counts[0] += 1
        # The degree-feasible templates use only pairs or the triple as J.
        sup = (22, None, None, n[3]+n[7], None, n[5]+n[7], n[6]+n[7], n[7])
        options = {}
        for x,hx in enumerate(n):
            if not hx:
                continue
            opts = [(J,threshold,L) for J,threshold,L in rules[x] if sup[J] >= threshold]
            if not opts:
                break
            options[x] = opts
        else:
            counts[1] += 1
            # For a low-incidence v every option is a 9+3 split. Each a in J
            # has all nine H-neighbors prescribed (w plus the eight helpers).
            # Thus *every* outside common neighbor of J must be adjacent to v.
            load = [pc(y) for y in range(8)]
            for x,opts in options.items():
                if pc(x) > 1:
                    continue
                required_mask = 0
                for J,threshold,L in opts:
                    assert L == 9 and not (x & J) and sup[J] == threshold
                    required_mask |= J
                for y in options:
                    if y & required_mask == required_mask:
                        assert x != y
                        load[y] += n[x]
            peak = max(load[y] for y in options)
            min_joint_peak = peak if min_joint_peak is None else min(min_joint_peak, peak)
            counts[2] += int(peak <= 9)
            if len(examples) < 4:
                examples.append((n, {y:load[y] for y in options}, peak))
    print("H[A] edges:", pairs[:eA], "degree-feasible / individually supported / joint-capacity survivors:",
          counts, "min joint peak:", min_joint_peak, "examples (n[0..7], load, peak):", examples)
    for i,c in enumerate(counts):
        labelled[i] += comb(3,eA)*c

print("All labelled H[A], before pruning:", 8*comb(29,7),
      "after successive filters:", labelled)
```
