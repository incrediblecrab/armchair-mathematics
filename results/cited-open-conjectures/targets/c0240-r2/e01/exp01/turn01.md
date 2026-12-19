```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y - 1) & x

def test(n, D):
    D = sorted(D)
    k = len(D)
    cap = 1 << k
    shifts = [sum(1 << ((d+t) % n) for d in D) for t in range(n)]
    support = defaultdict(int)
    for t, T in enumerate(shifts):
        for x in submasks(T):
            support[x] |= 1 << t

    # A hole with only one witnessing shift forces every hole into that
    # translate, giving at most cap. In a violation, pick a largest hole
    # and translate the whole family so that this hole lies inside D.
    anchors = sorted({(x.bit_count(), support[x]) for x in submasks(shifts[0])
                      if x and support[x].bit_count() >= 2})
    bins = defaultdict(list)
    for y, s in support.items():
        if s.bit_count() >= 2:
            bins[y.bit_count(), s].append(y)

    profile = [0] * (k+1)
    nodes = 0

    def search(groups, weight):
        nonlocal nodes
        nodes += 1
        if weight <= cap:
            return None
        # All holes of one signature have identical compatibility.
        # Either omit that signature or omit every incompatible signature.
        for s in sorted(groups, key=int.bit_count):
            bad = [u for u in groups if not (s & u)]
            if bad:
                w = sum(len(groups[u]) for u in bad)
                if weight-w > cap:
                    excluded = set(bad)
                    hit = search({u:v for u,v in groups.items() if u not in excluded},
                                 weight-w)
                    if hit is not None:
                        return hit
                if weight-len(groups[s]) > cap:
                    return search({u:v for u,v in groups.items() if u != s},
                                  weight-len(groups[s]))
                return None
        return [y for ys in groups.values() for y in ys][:cap+1]

    for r, a in anchors:
        groups = defaultdict(list)
        for (size, s), ys in bins.items():
            if size <= r and s & a:
                groups[s].extend(ys)
        total = sum(map(len, groups.values()))
        profile[r] = max(profile[r], total)
        if total > cap:
            hit = search(groups, total)
            if hit is not None:
                assert len(set(hit)) == cap+1
                assert all(any(((x|y) & ~T) == 0 for T in shifts)
                           for x,y in combinations_with_replacement(hit, 2))
                print("COUNTEREXAMPLE n, D, decimal hole masks:",
                      n, D, sorted(hit), flush=True)
                raise SystemExit
    return tuple(profile), nodes

def run(label, cases):
    counts = Counter()
    peaks = Counter()
    branches = 0
    for n, D in cases:
        profile, nodes = test(n, D)
        counts[1 << len(D)] += 1
        peaks[max(profile)] += 1
        branches += nodes
        if label == "seed":
            print("seed maximum candidate count by largest hole size 0..6:",
                  profile, flush=True)
    print(label, "exact maximum family size -> number of parameter cases:",
          dict(counts), "largest pre-branch pool:", max(peaks),
          "search nodes:", branches, flush=True)

run("seed", [(31, {0,1,2,3,10,11})])
for h in (3, 2):
    run(f"4+{h}: 8<=n<=40, all disjoint block offsets",
        ((n, set(range(4)) | set(range(b,b+h)))
         for n in range(8,41) for b in range(4,n-h+1)))
run("parity: 4<=m<=30, all a mod m giving seven points",
    ((2*m, D) for m in range(4,31) for a in range(m)
     if len(D := {0,2,4,6,1,(1+2*a)%(2*m),(1+4*a)%(2*m)}) == 7))
```
