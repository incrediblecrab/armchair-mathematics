```python
from itertools import combinations
from math import comb

rows = {
    5: [(11, 7), (12, 8), (13, 8)],
    6: [(13, 8), (14, 9), (15, 9), (15, 10), (16, 11), (17, 10), (17, 11)],
    7: [(14, 9), (15, 10), (16, 11), (17, 11)],
}

def q(i):
    return comb(max(i - 1, 0), 2)

def audit_chords(k):
    chords = [(a, b) for a, b in combinations(range(k), 2) if b - a > 1]
    L = len(chords)
    first, second = [L + 1] * (k + 1), [L + 1] * (k + 1)
    assignments = 0
    for mask in range(1 << k):
        i = mask.bit_count()
        slots = [0, 0, 0]
        for a, b in chords:
            slots[((mask >> a) & 1) + ((mask >> b) & 1)] += 1
        # u, b, h count present F-chords with 0, 1, 2 ends in I.
        for u in range(slots[0] + 1):
            for b in range(slots[1] + 1):
                for h in range(slots[2] + 1):
                    absent_A = L - u - b - h
                    incidence = b + 2*h
                    first[i] = min(first[i], absent_A + u)
                    # Orient absent_A <= absent_B and take the weakest absent_B.
                    second[i] = min(second[i], 2*absent_A + u + incidence - L)
                    assignments += comb(slots[0], u)*comb(slots[1], b)*comb(slots[2], h)
    assert assignments == 1 << (k + L)
    assert first == [q(k-i) for i in range(k+1)]
    assert second == [q(i) for i in range(k+1)]
    print("chord audit k, assignments, first minima, second minima:",
          k, assignments, first, second)

total = small = large = rejected = 0
margins = []
for k, group in rows.items():
    audit_chords(k)
    for m, d in group:
        o, L = m - k, comb(k-1, 2)
        sat_path = (5*m-4+5)//6 if k == 5 else m - m//{6: 10, 7: 14}[k]
        D0 = comb(m-1, 2) + m - sat_path
        lam = o*d + L + 1 - D0
        allowed = {0}
        for p in range(1, o+1):
            total += 1
            Z = (o-p)*d + p*p + 2*(L+1) - D0
            first_ok = Z >= q(max(k-p, 0))
            second_ok = Z >= min(L + q(i) - (d-p)*i for i in range(k+1))
            if first_ok and second_ok:
                allowed.add(p)
        r = 0
        while r+1 in allowed:
            r += 1
        far = sorted(p for p in allowed if p > r)
        small += r
        large += len(far)
        rejected += o + 1 - len(allowed)
        u = d-k+1-r
        print("row (k,m,d), D0, lambda, allowed positive, final o(u+1) vs 2lambda:",
              (k,m,d), D0, lam, sorted(allowed-{0}), (o*(u+1), 2*lam))
        assert u >= 1 and o*(u+1) > 2*lam
        if not far:
            continue
        P = min(far)
        T = k-1+o-P
        for p in far:
            Z = p*p + (o-p)*d + 2*(L+1) - D0
            gap = (p-T)*(T+1) - Z
            assert p > T and gap > 0 and P > 2*r
            margins.append(gap)

            # ONE third outsider set C. Its counts in A∩B, A\B, B\A
            # determine both distances, even when the path orders differ.
            # Relax the capacity outside A∪B; this only admits more triples.
            need = T+1-(k-1)
            survivors = []
            for w in range(o-p+1):
                for x in range(need, p):  # repaired endpoint in A\B is not in C
                    for y in range(need, p):
                        if w+x+y > o:
                            continue
                        ac, bc = o-w-x, o-w-y
                        assert ac < P and bc < P and p <= ac+bc
                        if ac in allowed and bc in allowed:
                            survivors.append((w,x,y))
            print("  far (p,T,Z,gap), same-C survivors:", (p,T,Z,gap), survivors)
            assert not survivors

print("rows, positive distances, rejected by ledger, small positive, large:",
      sum(map(len, rows.values())), total, rejected, small, large)
print("large-distance margins:", margins)
print("difference from requested (133,13):", (total-133, large-13))
```
