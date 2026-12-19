```python
from pathlib import Path
import tempfile, sys, hashlib, struct
from functools import lru_cache

work = Path("/tmp/fourcolor-audit-dd447rlb")
if not (work / "profiles.py").is_file():
    raise RuntimeError("The first run's audit module was not retained")
sys.path.insert(0, str(work))

src = r'''
from profiles import words, lattice, entry, literal_entry, TERM
from functools import lru_cache
from hashlib import sha256
from struct import pack
from collections import Counter

def subdomain(p):
    return sum(1 << h for h in range(16) if (h & p) == h)

def domains(o):
    past = [0]
    for x in o:
        past.append(past[-1] | (1 << x))
    return tuple(map(subdomain, past))

def norm(xs):
    return tuple(sorted(set(xs)))

def gaps_for_key(o, key):
    # key[j] is the entry set restricted to masks formed before occurrence j.
    d = domains(o)
    return tuple(lattice(norm(x & d[i] for x in (TERM,) + key[i:]))
                 for i in range(9))

def compact(o):
    d = domains(o)
    def walk(i, gens, suffix):
        if i < 0:
            yield suffix
            return
        c = 1 << o[i]
        p = d[i]
        nxt = norm(entry(w,c) & p for w in lattice(gens))
        old = tuple(x & p for x in gens)
        for t in nxt:
            yield from walk(i-1, norm(old+(t,)), (t,)+suffix)
    yield from walk(7, (TERM,), ())

# Independent recursion: use plain tuples of actual masks; retire histories
# exactly when a missing color has no occurrence in the remaining suffix.
# Form all monotone formulas over exits using nonempty DNF. Work on complete
# suffix keys, not incremental generator-set states.
def literal(o):
    past = [set(o[:i]) for i in range(9)]
    future = [set(o[i:]) for i in range(9)]
    possible = [tuple(h for h in range(16)
                      if all(not ((h>>a)&1) or a in p for a in range(4)))
                for p in past]
    dead = [frozenset(h for h in possible[i]
                      if any(not ((h>>a)&1) and a not in future[i] for a in range(4)))
            for i in range(9)]
    live = [frozenset(possible[i]) - dead[i] - {15} for i in range(9)]
    @lru_cache(None)
    def formulas(exits):
        meets = set()
        for x in exits:
            meets.update([a.intersection(x) for a in meets]+[x])
        joins = set()
        for x in meets:
            joins.update([a.union(x) for a in joins]+[x])
        return frozenset(joins)
    @lru_cache(None)
    def bits(S):
        return sum(1 << h for h in S)
    @lru_cache(None)
    def gap(i, exits):
        # Remove forced answers for the DNF; put them back in each result.
        generators = frozenset(X & live[i] for X in exits)
        return tuple(sorted(bits(R | dead[i]) for R in formulas(generators)))
    @lru_cache(None)
    def extension(i, G):
        c = 1 << o[i-1]
        return tuple(sorted(set(
            frozenset(h for h in possible[i-1] if (1 << (h|c)) & W)
            for W in G), key=bits))
    def walk(i, suffix):
        term = frozenset(h for h in possible[i] if h != 15)
        exits = frozenset((term,)+suffix)
        G = gap(i, exits)
        if i == 0:
            yield tuple(map(bits,suffix)), (G,)
            return
        for t in extension(i,G):
            for key, prefixgaps in walk(i-1, (t,)+suffix):
                yield key, prefixgaps+(G,)
    yield from walk(8, ())
    formulas.cache_clear()
    bits.cache_clear()
    gap.cache_clear()
    extension.cache_clear()

def verify(o):
    # Consume keys individually; counts alone cannot pass this test.
    keys = set(compact(o))
    count = len(keys)
    fingerprint = sha256()
    gapids = {}
    gap_digest = sha256()
    d = domains(o)
    @lru_cache(None)
    def intgap(i, suffix):
        return lattice(norm(x & d[i] for x in (TERM,)+suffix))
    def intern(g):
        if g not in gapids:
            gapids[g] = len(gapids)
            gap_digest.update(pack("<H",len(g)) + pack("<"+"H"*len(g),*g))
        return gapids[g]
    for key, gaps in literal(o):
        if key not in keys:
            raise AssertionError(("missing or duplicate canonical key",o,key))
        keys.remove(key)
        for i,g in enumerate(gaps):
            expected = intgap(i,key[i:])
            if g != expected:
                raise AssertionError(("first gap mismatch",o,key,i,g,expected))
        fingerprint.update(pack("<8H",*key)+pack("<9I",*(intern(g) for g in gaps)))
    if keys:
        raise AssertionError(("first omitted canonical key",o,min(keys)))
    intgap.cache_clear()
    fingerprint.update(gap_digest.digest())
    return count, len(gapids), fingerprint.digest()

def main():
    H = sha256()
    rows = []
    for o in sorted(words()):
        n,g,d = verify(o)
        H.update(bytes(o)+d)
        rows.append(("".join(str(a+1) for a in o),n,g))
    print("canonical achievable-prefix entry keys:",sum(r[1] for r in rows))
    print("all per-key gap vectors compared:",9*sum(r[1] for r in rows))
    print("orders:",len(rows),"range:",min(rows,key=lambda r:r[1]),max(rows,key=lambda r:r[1]))
    print("first/last five (word, profiles, distinct gaps):",rows[:5],rows[-5:])
    print("profile-key and gap fingerprint:",H.hexdigest())
    print("difference from reported count:",sum(r[1] for r in rows)-111869)

if __name__ == "__main__":
    main()
'''
p = work / "compact.py"
p.write_text(src, encoding="ascii")
exec(compile(src, str(p), "exec"), {"__name__":"__main__"})
```
