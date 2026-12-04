```python
from pathlib import Path
import tempfile, runpy, shutil

root = Path(tempfile.mkdtemp(prefix="k4-profile-audit-", dir=Path.cwd())).resolve()
print("Persistent artifact directory:", root, flush=True)

(root / "profiles.py").write_text(r'''
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from struct import Struct, pack
import json

ROOT = Path(__file__).resolve().parent
KEY = Struct("<8B8H")
END = (1 << 15) - 1  # Bits 0 through 14: every actual mask except full.
HAS = {b: sum(1 << h for h in range(16) if h & b) for b in (1, 2, 4, 8)}

def orders(word=(), counts=()):
    if len(word) == 8:
        yield word
        return
    for c in range(min(4, len(counts) + 1)):
        a = list(counts)
        if c == len(a):
            a.append(0)
        if a[c] < 2:
            a[c] += 1
            yield from orders(word + (c,), tuple(a))

def domains(word):
    used = 0
    d = [1]  # Only the empty visited mask before the first occurrence.
    for c in word:
        used |= 1 << c
        d.append(sum(1 << h for h in range(16) if (h & used) == h))
    return tuple(d)

@lru_cache(maxsize=65536)
def lattice(generators):
    # Nonempty expressions only: a vertex cannot have zero successors.
    a = list(generators)
    seen = set(a)
    i = 0
    while i < len(a):
        u = a[i]
        for j in range(i):
            v = a[j]
            for z in (u & v, u | v):
                if z not in seen:
                    seen.add(z)
                    a.append(z)
        i += 1
    return tuple(sorted(a))

def profiles(word):
    d = domains(word)
    def visit(i, suffix, gaps):
        if i < 0:
            yield suffix, gaps
            return
        b = 1 << word[i]
        after = gaps[0]
        # Pull W back along H -> H | b, on the pre-occurrence domain.
        colored = {w & HAS[b] for w in after}
        entries = sorted({(x | (x >> b)) & d[i] for x in colored})
        later = {x & d[i] for x in after}
        for t in entries:
            gap = lattice(tuple(sorted(later | {t})))
            yield from visit(i - 1, (t,) + suffix, (gap,) + gaps)
    yield from visit(7, (), ((END,),))

@lru_cache(maxsize=65536)
def gap_bytes(gap):
    return pack("<" + "H" * (len(gap) + 1), len(gap), *gap)

def generate():
    keys_hash, with_gaps = sha256(), sha256()
    per_order, gap_sizes = {}, Counter()
    count = 0
    with (ROOT / "keys.bin").open("wb") as out:
        for word in orders():
            n = 0
            for entries, gaps in profiles(word):
                raw = KEY.pack(*word, *entries)
                out.write(raw)
                keys_hash.update(raw)
                with_gaps.update(raw)
                for gap in gaps:
                    with_gaps.update(gap_bytes(gap))
                    gap_sizes[len(gap)] += 1
                n += 1
            per_order["".join(map(str, word))] = n
            count += n
    manifest = dict(
        orders=len(per_order), keys=count, gap_closures=sum(gap_sizes.values()),
        keys_sha256=keys_hash.hexdigest(), keys_and_gaps_sha256=with_gaps.hexdigest(),
        gap_size_histogram=dict(sorted(gap_sizes.items())), keys_per_order=per_order,
    )
    (ROOT / "key-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({k:v for k,v in manifest.items() if k != "keys_per_order"}))
    print("Smallest/largest order batches:", min(per_order.items(), key=lambda p:p[1]),
          max(per_order.items(), key=lambda p:p[1]), flush=True)

if __name__ == "__main__":
    generate()
''', encoding="ascii")

(root / "FORMAT.txt").write_text("""\
keys.bin is headerless. Each 24-byte record is struct '<8B8H': eight
color indices 0..3 in topological order (named by first appearance),
then the eight entry predicates in forward occurrence order. Bit H of
a predicate tests the visited mask H, where bit c of H means color c.
Records sort lexicographically by word, then by REVERSED entry tuple.
The keys-and-gaps digest consumes each raw record followed by gaps 0..8.
Each gap is a uint16 little-endian length and that many strictly
increasing uint16 little-endian winning predicates. This specifies a
new reproducible serialization, not the unspecified historical one.

Normalize nonempty targets by adding unreachable second occurrences
where needed. Replace each old sink loop by an edge to a common fresh
uncolored sink, preserving the visit to the old sink. Prepend a forced
uncolored start, placed first. An empty target is a positional win.

Gap g follows g colored occurrences. Its prefix domain D_g consists of
all subsets of colors appearing in that prefix, not merely masks that
are reached. If an edge leaves gap g, every mask on which its entry
test is needed lies in D_g. At a later uncolored destination it remains
in the destination domain. At colored occurrence i it is in D_i before
the visit, and adding color i's label puts it in D_(i+1). Restriction
commutes with union and intersection. Thus dropping bits outside the
prefix domain cannot change any needed successor test. This applies
also to synthetic witnesses provided they obey the source domain and,
at a colored source, contain its color.

In a gap, reverse induction through uncolored vertices expresses each
winning predicate as a nonempty union (Adam) or intersection (Eve) of
successor entry predicates. Hence it belongs to the lattice generated
by the possible later colored entries and the terminal test. This is
a coverage argument, not permission to skip concrete same-gap edges.

A history may retire at gap g only if its actual mask, union the colors
of all occurrences strictly ahead, is not full. All descendants still
miss such a color under arbitrary moves and arbitrary memory updates.
Retirement must not require a separate controller state.
""", encoding="ascii")

runpy.run_path(str(root / "profiles.py"), run_name="__main__")
print("Available native compiler:", shutil.which("c++") or shutil.which("g++"))
```
