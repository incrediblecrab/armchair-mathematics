```python
from itertools import product
from collections import Counter

# In one row, all permitted internal matching edges have step 2.
# Removing the bridge ports leaves paths in the cyclic step-2 order.
def row_mates(n, ports):
    m = [None] * n
    for start in ports:
        j = (start + 2) % n
        while j not in ports:
            k = (j + 2) % n
            assert k not in ports and m[j] is None and m[k] is None
            m[j], m[k] = 2, -2
            j = (k + 2) % n
    assert {j for j in range(n) if m[j] is None} == set(ports)
    return m

# One-row factors of the four-row cyclic trace. State = four consecutive
# spins; a transition checks the middle of five and counts its black spin.
T = {}
for offset in (None, -2, 2):
    T[offset] = []
    for s in range(16):
        moves = []
        for e in (0, 1):
            p = 2*s + e
            a, b, x, d, z = [(p >> i) & 1 for i in (4, 3, 2, 1, 0)]
            used = int(b == x) + int(d == x)
            if used > 1:
                continue
            if offset is not None and used + ((a if offset == -2 else z) == x) > 1:
                continue
            moves.append((p & 15, x, used))
        T[offset].append(moves)

def trace(m, bits, port_weights):
    # Packed ordinary polynomial in black count. Base 2**bits exceeds the
    # total number of four-row colorings, so coefficients cannot carry.
    out = 0
    for init in range(16):
        v = [0]*16
        v[init] = 1
        for offset in m:
            w = [0]*16
            for s, val in enumerate(v):
                if val:
                    for q, x, used in T[offset][s]:
                        coeff = 1 if offset is not None else port_weights[x, used]
                        if coeff:
                            w[q] += (val * coeff) << (bits*x)
            v = w
        out += v[init]
    return out

def direct5(ports):
    n = 5
    rows = [row_mates(n, ports)] + [row_mates(n, {h}) for h in ports]
    opts = []
    for m in rows:
        rr = []
        for x in product(range(2), repeat=n):
            d = [int(x[i-1] == x[i]) + int(x[(i+1)%n] == x[i]) +
                 int(m[i] is not None and x[(i+m[i])%n] == x[i]) for i in range(n)]
            if max(d) <= 1:
                rr.append((x, d))
        opts.append(rr)
    counts, witness = Counter(), None
    for rr in product(*opts):
        if any(rr[0][0][h] == rr[j][0][h] and
               (rr[0][1][h] or rr[j][1][h]) for j,h in enumerate(ports, 1)):
            continue
        D = 2*sum(sum(x) for x,d in rr) - 4*n
        counts[D] += 1
        if abs(D) <= 2 and (witness is None or abs(D) < abs(witness[0])):
            witness = (D, [''.join(map(str,x)) for x,d in rr])
    return counts, witness

total = 0
for n in range(5, 32, 2):
    bits = 4*n+1
    mask = (1 << bits)-1
    leaf = row_mates(n, {0})
    # Condition the leaf trace on the central port's color and used row slot.
    L = {(c,u): trace(leaf, bits, {(x,v): int(x != c or not (u or v))
                                    for x in (0,1) for v in (0,1)})
         for c in (0,1) for u in (0,1)}
    best = Counter()
    zero_counts = []
    hardest = None
    for a in range(1, n, 2):
        for b in range(a, n-a, 2):
            c = n-a-b
            if c < b:
                continue
            # Dihedral symmetry permits sorted gaps in the step-2 order.
            # The three leaf rows can be independently rotated so their
            # bridge edges join equal columns, without changing the graph.
            ports = (0, 2*a % n, 2*(a+b) % n)
            m = row_mates(n, ports)
            packed = trace(m, bits, L)
            counts = {2*k-4*n: (packed >> (bits*k)) & mask for k in range(4*n+1)}
            counts = {d:v for d,v in counts.items() if v}
            assert counts and all(counts[-d] == v for d,v in counts.items())
            optimum = min(map(abs, counts))
            best[optimum] += 1
            zero_counts.append(counts.get(0,0))
            score = (optimum, -counts.get(0,0))
            if hardest is None or score > hardest[0]:
                hardest = (score, (a,b,c), tuple(sorted(counts)))
            if n == 5:
                direct, witness = direct5(ports)
                assert direct == counts
                print("n=5 ports", ports, "signed counts", sorted(counts.items()),
                      "witness (1=black; center then leaves)", witness)
            if optimum > 2:
                print("CANDIDATE", n, ports, "step-2 gaps", (a,b,c), "counts", counts)
    total += sum(best.values())
    print("n", n, "classes by min |D|", dict(best), "range of #D=0",
          (min(zero_counts),max(zero_counts)), "hardest gaps/support", hardest[1:])
print("total three-bridge gap classes", total)
```
