```python
from collections import Counter
from itertools import combinations, permutations
from math import comb
from time import monotonic

# Extend the same half-threshold test. A choice can win only if its
# eligible pool contains at least 1,024 NONEMPTY omissions, plus empty.
K = (4, 6, 8)
T = 1024
orders = [p for p in permutations((3, 2, 1)) if p[0] < p[-1]]
stats = Counter()
spectrum = Counter()
peaks = {}
survivors = []
start = monotonic()

def positions(m):
    return tuple(i for i in range(m.bit_length()) if (m >> i) & 1)

def qualifying_rows(ws, k):
    need = T * (k//2 - 1) // 2
    shifts = sorted(range(1, len(ws)), key=ws.__getitem__, reverse=True)
    prefix = [0]
    for h in shifts:
        prefix.append(prefix[-1] + ws[h])
    def visit(i, q, total, row):
        if not q:
            if total >= need:
                yield (0,) + row
            return
        for j in range(i, len(shifts)-q+1):
            if total + prefix[j+q] - prefix[j] < need:
                break
            h = shifts[j]
            yield from visit(j+1, q-1, total+ws[h], row+(h,))
    yield from visit(0, k-1, 0, ())

def eligible(H, hosts):
    k, r = len(H), len(H)//2
    coeff = [0 if j < r else (-1)**(j-r)*comb(j-1,r-1)
             for j in range(k+1)]
    intersections = [(1 << len(hosts))-1]
    result = 1
    for h in H:
        offset = len(intersections)
        for i in range(offset):
            z = intersections[i] & hosts[h]
            intersections.append(z)
            result += coeff[i.bit_count()+1] * ((1 << z.bit_count())-1)
    return result

for n in range(26, 81):
    half = n//2
    allbits = (1 << n)-1
    for a,b,c in combinations(range(1,n-10), 3):
        for l2,l3,l4 in orders:
            d = (15 | (((1<<l2)-1) << (4+a))
                    | (((1<<l3)-1) << (4+l2+b))
                    | (((1<<l4)-1) << (4+l2+l3+c)))
            stats["D"] += 1
            dd = (d << n) | d
            m = [(d & (dd >> h)).bit_count() for h in range(1,half+1)]
            maximum = max(m)
            if maximum <= 7:
                continue
            overlap = [10]+m+(m[-2::-1] if n%2==0 else m[::-1])
            assert len(overlap)==n
            spectrum[maximum, overlap[1:].count(maximum)] += 1
            ws = [(1<<j)-1 for j in overlap]
            top = sorted(ws[1:],reverse=True)
            hosts = None
            for k in K:
                r = k//2
                if sum(top[:k-1]) < T*(r-1)//2:
                    continue
                stats[k,"D passing row bound"] += 1
                for H in qualifying_rows(ws,k):
                    # Each pair-intersection contains ws[h-g] nonempty
                    # omissions; every eligible nonempty omission counts
                    # at least C(r,2) times among these pairs.
                    rows = [sum(ws[(g-h)%n] for g in H if g!=h) for h in H]
                    if rows[0] != max(rows) or sum(rows) < 2*T*comb(r,2):
                        continue
                    H0 = tuple(sorted(H))
                    if any(tuple(sorted((g-h)%n for g in H)) < H0
                           for h,v in zip(H,rows) if v==rows[0]):
                        continue
                    stats[k,"shift orbits passing pair bound"] += 1
                    if hosts is None:
                        hosts = [((d<<h)&allbits) | (d>>(n-h)) for h in range(n)]
                    e = eligible(H0,hosts)
                    assert e-1 <= sum(rows)//(2*comb(r,2))
                    if k not in peaks or e > peaks[k][0]:
                        peaks[k] = (e,n,positions(d),H0,sum(rows)//2)
                    if e >= 1025:
                        stats[k,"need matching"] += 1
                        if len(survivors)<12:
                            survivors.append((e,n,positions(d),H0))
    if n in (40,60,80):
        print("through",n,"D modulo translation/reflection",stats["D"],
              "seconds",round(monotonic()-start,1),flush=True)

expected = sum(3*comb(n-11,3) for n in range(26,81))
assert stats["D"] == expected
print("distinct-host overlap >=8: (maximum, number of shifts attaining it):",
      sorted(spectrum.items()))
for k in K:
    print("k",k,"D passing row bound",stats[k,"D passing row bound"],
          "H orbits passing pair bound",stats[k,"shift orbits passing pair bound"],
          "peak (eligible,n,D,H,pair sum) among these",peaks.get(k),
          "eligible >=1025",stats[k,"need matching"])
print("survivors requiring exact weighted matching:",survivors)
```
