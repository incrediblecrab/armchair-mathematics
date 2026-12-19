```python
from math import comb

def lr_tableaux(s, t, k, M):
    n, g, r = s + 1, M*t, M*(s*t-k)
    target = (2*r,) + (r,)*(s-1)

    def fill(rows, used):
        future = n - len(rows) - 1
        if future < 0:
            assert used == target
            yield rows
            return

        # The lattice-word condition makes successive used-content
        # partitions interlace. Look ahead through the remaining rows.
        lo = [max(0, target[j+future] - used[j]) if j+future < s else 0
              for j in range(s)]
        hi = [min(target[j] - used[j], used[j-1] - used[j] if j else r)
              for j in range(s)]
        col = [g + sum(rows[-1][:j]) if rows else r for j in range(s)]
        row = [0]*s

        def write(j, left):
            if j == s:
                if left == 0:
                    b = tuple(row)
                    yield from fill(rows + (b,), tuple(x+y for x, y in zip(used, b)))
                return
            # At most col[j] cells of this row can have entry <= j+1:
            # overlapping cells must have strictly smaller entries above.
            lower = max(lo[j], left - sum(hi[j+1:]))
            upper = min(hi[j], left - sum(lo[j+1:]), col[j] - (r-left))
            for x in range(lower, upper+1):
                row[j] = x
                yield from write(j+1, left-x)

        yield from write(0, r)

    yield from fill((), (0,)*s)

profiles, base_vectors = {}, {}
checks = total_tableaux = 0
for s in range(1, 6):
    for t in range(1, 4):
        for k in range(1, t+1):
            profile = []
            for M in range(1, 5):
                r, g = M*(s*t-k), M*t
                seen = set()
                for rows in lr_tableaux(s, t, k, M):
                    # Recover the proposed composition from the actual skew
                    # LR tableau, without imposing it in the enumeration.
                    m = tuple(row[0] for row in rows[1:])
                    assert sum(m) == r and all(0 <= x <= g for x in m)
                    assert m not in seen, (s,t,k,M,m)
                    seen.add(m)
                    prior = 0
                    for i, x in enumerate(m, 2):
                        expected = [0]*s
                        expected[0] = x
                        expected[i-2] += prior
                        if i <= s:
                            expected[i-1] += r-prior-x
                        assert tuple(expected) == rows[i-1], (s,t,k,M,rows,m)
                        prior += x
                count = len(seen)
                assert count == comb(M*k+s-1, s-1), (s,t,k,M,count)
                profile.append(count)
                checks += 1
                total_tableaux += count
                if M == 1 and (s,t,k) in [(2,2,2), (3,1,1), (4,1,1)]:
                    base_vectors[s,t,k] = sorted(seen)
            profiles[s,t,k] = tuple(profile)

print("Exact LR counts checked:", checks, "individual tableaux:", total_tableaux)
print("All base-3 cases in grid (s,t,k):")
for key, profile in profiles.items():
    if profile[0] == 3:
        print(key, profile)
for (s,t,k), vectors in base_vectors.items():
    q = s*t-k
    lam = tuple(i*t for i in range(s,-1,-1))
    mu = (2*q,) + (q,)*(s-1) + (0,)
    nu = tuple(x+q for x in lam)
    print("triple:", lam, mu, nu, "base vectors:", vectors,
          "L(1..4):", profiles[s,t,k])
```
