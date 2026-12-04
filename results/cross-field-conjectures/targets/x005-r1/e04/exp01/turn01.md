```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="fourcolor-audit-"))
src = r'''
from functools import lru_cache
from collections import defaultdict, Counter
from itertools import combinations
from hashlib import sha256
from struct import pack

TERM = 0x7fff  # bit h is set iff h is a winning post-visit mask
HAS = {c: sum(1 << h for h in range(16) if h & c) for c in (1,2,4,8)}

def words(prefix=()):
    if len(prefix) == 8:
        yield prefix
        return
    for a in range(min(4, max(prefix, default=-1) + 2)):
        if prefix.count(a) < 2:
            yield from words(prefix + (a,))

def pairings(rest):
    if not rest:
        yield ()
        return
    for j in rest[1:]:
        for tail in pairings(tuple(i for i in rest if i not in (rest[0], j))):
            yield ((rest[0], j),) + tail

def pairing_word(p):
    return tuple(next(a for a, pair in enumerate(p) if i in pair) for i in range(8))

@lru_cache(None)
def lattice(gens):
    found = set(gens)
    todo = list(gens)
    while todo:
        a = todo.pop()
        for b in tuple(found):
            for d in (a & b, a | b):
                if d not in found:
                    found.add(d)
                    todo.append(d)
    return tuple(sorted(found))

@lru_cache(None)
def dnf(gens):
    # All nonempty disjunctions of nonempty conjunctions.
    terms = set()
    for g in reversed(gens):
        terms |= {t & g for t in terms} | {g}
    forms = set()
    for t in sorted(terms):
        forms |= {f | t for f in forms} | {t}
    return tuple(sorted(forms))

def entry(post, c):
    z = post & HAS[c]
    return z | (z >> c)

@lru_cache(None)
def literal_entry(post, c):
    return sum(1 << h for h in range(16) if post & (1 << (h | c)))

def add_exit(gens, t):
    return tuple(sorted(set(gens) | {t}))

def audit_order(o):
    # A canonical key is (word, T_0,...,T_7), where T_i is the entry set.
    # Also count full post-set keys, without identifying equal entry sets.
    # The trie is compared symbol-by-symbol. Sharing a subtrie is allowed
    # only at identical (remaining prefix, set of later exits).
    seen = set()
    digest = sha256()
    @lru_cache(None)
    def visit(i, gens):
        gap = lattice(gens)
        other = dnf(gens)
        assert gap == other, ("gap", o, i, gens, gap, other)
        seen.add((i, gens))
        digest.update(pack("<bHH", i, len(gens), len(gap)))
        for x in gens + gap:
            digest.update(pack("<H", x))
        if i < 0:
            return (1, 1)
        c = 1 << o[i]
        by_entry = defaultdict(list)
        for w in gap:
            by_entry[entry(w, c)].append(w)
        # Second encoding: enumerate entry sets via literal mask substitution
        # and retain all compatible post sets. This checks both notions of key.
        alternative = defaultdict(set)
        for w in other:
            alternative[literal_entry(w, c)].add(w)
        assert {k:set(v) for k,v in by_entry.items()} == dict(alternative), (
            "profile extension", o, i, gens, by_entry, alternative)
        nentry = npost = 0
        for t in sorted(by_entry):
            a, b = visit(i-1, add_exit(gens, t))
            nentry += a
            npost += len(by_entry[t]) * b
        return nentry, npost
    counts = visit(7, (TERM,))
    visit.cache_clear()
    return counts, len(seen), digest.digest()

def main():
    a = sorted(words())
    b = sorted(pairing_word(p) for p in pairings(tuple(range(8))))
    assert a == b and len(set(a)) == 105
    totals = Counter()
    compression = 0
    digest = sha256()
    rows = []
    for o in a:
        (ne, nw), ns, d = audit_order(o)
        totals["entry"] += ne
        totals["post"] += nw
        compression += ns
        digest.update(bytes(o) + d)
        rows.append(("".join(str(x+1) for x in o), ne, nw))
    print("order generators agree:", len(a))
    print("joint entry keys:", totals["entry"], "joint unrestricted post keys:", totals["post"])
    print("distinct suffix-trie nodes checked (summed over orders):", compression)
    print("canonical trie and gap fingerprint:", digest.hexdigest())
    print("entry-key range:", min(rows, key=lambda x:x[1]), max(rows, key=lambda x:x[1]))
    print("first/last five (order, entry, post):", rows[:5], rows[-5:])
    print("which convention reproduces 111869:", [k for k,v in totals.items() if v == 111869])

if __name__ == "__main__":
    main()
'''
p = work / "profiles.py"
p.write_text(src, encoding="ascii")
print("audit directory:", work, flush=True)
exec(compile(src, str(p), "exec"), {"__name__":"__main__"})
```
