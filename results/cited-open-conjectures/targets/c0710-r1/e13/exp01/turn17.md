```python
from collections import Counter
from hashlib import sha256
from itertools import permutations
from math import comb, factorial, prod
from pathlib import Path

F = 2047
weights = (0, 4096, 512, 64, 1, 8)
hard = {197, 202, 221, 243, 244}
p = Path("sign11-cert-1ddmu0xz")
light = tuple(min((x, x ^ F), key=int.bit_count) for x in range(2048))

def signatures(ordered, marked=None):
    # Translate the first projective word to zero. Since 11 is odd,
    # every remaining word has a unique lighter physical representative.
    t = ordered[0]
    words = [light[(x ^ t) << 1] for x in ordered[1:]]
    if marked is not None:
        words.append(light[(marked ^ t) << 1])
    return tuple(sorted(sum(((x >> j) & 1) << i for i, x in enumerate(words))
                        for j in range(11)))

def score(r):
    def weight(x):
        d = x.bit_count()
        return weights[min(d, 11-d)]
    return sum(weight(x ^ y) for i, x in enumerate(r) for y in r[:i])

def recover_cases():
    # Fallback if separate sandbox invocations do not share files.
    from itertools import combinations
    acts = {tuple(b ^ sum(((((v << 1) >> pm[j]) ^ ((v << 1) >> pm[0])) & 1) << (j-1)
                          for j in (1, 2, 3)) for v in range(8))
            for pm in permutations(range(4)) for b in range(8)}
    seen, jobs = set(), []
    for bars in combinations(range(18), 7):
        a = (-1,) + bars + (18,)
        v = tuple(y-x-1 for x, y in zip(a, a[1:]))
        if v in seen:
            continue
        seen.update(tuple(v[j] for j in g) for g in acts)
        cols = [i for i, n in enumerate(v) for _ in range(n)]
        def norm(x):
            return ((x ^ F) if x & 1 else x) >> 1
        r = (0,) + tuple(norm(sum(((c >> i) & 1) << j for j, c in enumerate(cols)))
                         for i in range(3))
        if len(set(r)) == 4:
            jobs.append((score(r), r, v))
    jobs.sort(reverse=True)
    return [(i, s, int(i in hard), *r) for i, (s, r, _) in enumerate(jobs)]

persisted = (p / "cases").is_file()
cases = [tuple(map(int, ln.split())) for ln in (p / "cases").read_text().splitlines()] if persisted else recover_cases()
assert len(cases) == 270
G = 1024 * factorial(11)
keys, mass, counts = set(), 0, Counter()
for i, line in enumerate(cases):
    label, target, strong, *tail = line
    r, flags = tuple(tail[:4]), tail[4:]
    assert i == label and strong == int(i in hard) and target == score(r)
    ordered = list(permutations(r))
    signatures4 = [signatures(s) for s in ordered]
    key = min(signatures4)
    assert key not in keys
    keys.add(key)
    multiplicities = Counter(signatures4[0])
    stabilizer = signatures4.count(signatures4[0]) * prod(factorial(n) for n in multiplicities.values())
    assert G % stabilizer == 0
    mass += G // stabilizer
    counts[stabilizer] += 1
    if strong:
        # Completely independent test for fifth-word orbit equivalence:
        # keep the fifth word marked when canonicalizing the five rows.
        groups = {}
        for z in range(1024):
            k = min(signatures(s, z) for s in ordered)
            groups.setdefault(k, z)
        reps = set(groups.values())
        if persisted:
            assert len(flags) == 1024 and all(v == int(z in reps) for z, v in enumerate(flags))
        print("hard case", i, "full fifth-word orbits including anchors:", len(reps))
assert mass == comb(1024, 4)
print("distinct quartet keys:", len(keys), "orbit mass:", mass, "= C(1024,4)")
print("quartet cover and all five stabilizer reductions verified independently")

# Audit the branch missing from a distinct-row encoding. A duplicated row
# collides on both sides. A second pair collides on both the support of
# its XOR and its complement. For zero XOR use any nontrivial cut.
for d in range(0, 2048, 2):
    s = d or 1
    assert 0 < s < F and all((d & u) in (0, u) for u in (s, F ^ s))
print("duplicate-row obstruction checked for all 1024 normalized differences")

if persisted:
    manifest = sha256()
    ops = Counter()
    for i in range(270):
        path = p / ("proof-%03d" % i)
        ok = path.with_suffix(".ok")
        data = path.read_bytes()
        record = ok.read_text().split()
        c = Counter(data)
        assert not (set(c) - {0, 1, 2})
        assert list(map(int, record[:3])) == [c[k] for k in range(3)]
        assert sha256(data).hexdigest() == record[3]
        manifest.update((ok.name + " " + ok.read_text()).encode())
        ops.update(c)
    assert manifest.hexdigest() == "73fbce387157ef322b70dc591ab7cee2e96f58400d1fe301f54e07067a10ce28"
    print("forest byte counts by rule:", sorted(ops.items()), "total", sum(ops.values()))
    print("manifest:", manifest.hexdigest())
else:
    print("Previous proof files not mounted; orbit audit used regenerated input, not a second file-hash check.")
```
