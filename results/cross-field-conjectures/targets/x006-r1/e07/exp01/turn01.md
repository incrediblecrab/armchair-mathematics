```python
from itertools import permutations, product
from time import monotonic
from collections import Counter
from hashlib import sha256

seed = [(-2,-2,-2), (-3,-3,-3), (2,2,3), (-2,-2,-3),
        (2,3,2), (0,0,-2), (3,2,2)]
small = sorted({p for c in seed for p in permutations(c)})
large = sorted({tuple(s*x for x in c) for c in product((0,2,3), repeat=3)
                for s in (-1,1)})
assert (len(small), len(large)) == (11,53)

# Each 16-bit lane stores (32-D) starting at bit 3, and R in bits 0,1.
# For R in {0,2,3}, bitwise OR is maximum.
one = sum(1 << (16*i) for i in range(3))
guards = (32768+4)*one
root = (32*8*one,)

def moves(c):
    return [(sum(((3*int(i==j)-1)*x)*8*(1 << (16*i))
                 for i,x in enumerate(c)),
             sum(max(0, -x if i==j else x) << (16*i)
                 for i,x in enumerate(c))) for j in range(3)]

def advance(F, ops):
    raw = set()
    for delta, repair in ops:
        for s in F:
            f = (s + delta) | repair
            z = ((f >> 3) & (4095*one)) + 3*(f & (3*one)) + (4096-32)*one
            if (z & (4096*one)) == 4096*one:
                raw.add(f)
    kept, flagged = [], []
    for f in sorted(raw, reverse=True):
        if not any(((p-f) & guards) == guards for p in flagged):
            kept.append(f)
            flagged.append(f | guards)
    return tuple(kept)

def unpack(s):
    return tuple((((s >> (16*i+3)) & 4095)-32, (s >> (16*i)) & 3)
                 for i in range(3))

def scalar_children(F, c):
    out = set()
    for s in F:
        for j in range(3):
            f = tuple((b+(3*int(i==j)-1)*x, max(r, -x if i==j else x))
                      for i,((b,r),x) in enumerate(zip(s,c)))
            if all(b+3*r >= 0 for b,r in f):
                out.add(f)
    return out

def scalar_covers(F, E):
    return all(any(all(b>=d and r>=v for (b,r),(d,v) in zip(f,e))
                   for f in F) for e in E)

def partition_certificate(word):
    full = (1 << len(word))-1
    unions = {0}
    for i in range(3):
        row = [c[i] for c in word]
        valid = []
        for mask in range(full+1):
            total = own = repair = 0
            for t,x in enumerate(row):
                total += x
                held = (mask >> t) & 1
                own += held*x
                repair = max(repair, -x if held else x)
                if 3*(own+repair) < total:
                    break
            else:
                valid.append(mask)
        unions = {u|v for u in unions for v in valid if not u&v}
        print("row", i+1, "retained masks", len(valid),
              "reachable unions", len(unions), flush=True)
    print("full mask reachable:", full in unions, flush=True)
    assert full not in unions

def search(A, seconds):
    start = monotonic()
    ops = list(map(moves,A))
    refs, parents, via, depths = [root], [-1], [-1], [0]
    lookup, edges = {root:0}, []
    counts = Counter()
    seen_depth = -1
    head = 0
    widest = 1
    print("ALPHABET", len(A), A, flush=True)
    while head < len(refs):
        depth = depths[head]
        if depth != seen_depth:
            print("BFS depth", depth, "retained at this depth", len(refs)-head,
                  "edges checked", len(edges), flush=True)
            seen_depth = depth
        if monotonic()-start >= seconds or len(refs)>=12000 or depth>=500:
            print("INTERRUPTED; no all-length exclusion. Completed source nodes", head,
                  "of", len(refs), "through source depth", depth-1,
                  "edges", len(edges), "max Pareto size", widest, dict(counts), flush=True)
            return
        ancestors = []
        h = head
        while h != -1:
            ancestors.append(h)
            h = parents[h]
        ancestors = tuple(reversed(ancestors))
        aset = set(ancestors)
        for k,c in enumerate(A):
            child = advance(refs[head], ops[k])
            widest = max(widest,len(child))
            if not child:
                word = [c]
                h = head
                while parents[h] != -1:
                    word.append(A[via[h]])
                    h = parents[h]
                word.reverse()
                print("EMPTY; ordered columns:", word, flush=True)
                partition_certificate(word)
                return True
            target = lookup.get(child)
            if target is not None and target in aset:
                kind = "exact ancestor"
            else:
                flagged = tuple(f | guards for f in child)
                cache = {}
                def dominates_state(e):
                    if e not in cache:
                        cache[e] = any(((f-e)&guards)==guards for f in flagged)
                    return cache[e]
                def covers(h):
                    return all(dominates_state(e) for e in refs[h])
                anc = next((h for h in ancestors if covers(h)), None)
                if anc is not None:
                    target, kind = anc, "cover ancestor"
                elif target is not None:
                    kind = "exact cross-reference"
                else:
                    target = next((h for h in range(len(refs))
                                   if h not in aset and covers(h)), None)
                    if target is None:
                        target, kind = len(refs), "new"
                        lookup[child] = target
                        refs.append(child)
                        parents.append(head)
                        via.append(k)
                        depths.append(depth+1)
                    else:
                        kind = "cover cross-reference"
            edges.append(target)  # source=head, column=k; target is the coverage witness
            counts[kind] += 1
        head += 1

    # Independent replay: no packed arithmetic, Pareto pruning, or ancestor logic.
    S = [tuple(map(unpack,F)) for F in refs]
    assert S[0] == (((0,0),(0,0),(0,0)),)
    assert len(edges) == len(A)*len(S) and all(S)
    for h,F in enumerate(S):
        for k,c in enumerate(A):
            assert scalar_covers(scalar_children(F,c), S[edges[h*len(A)+k]])
    digest = sha256(b''.join(t.to_bytes(4,'little') for t in edges)).hexdigest()
    print("VERIFIED CLOSURE", len(A), "columns;", len(refs), "references;",
          len(edges), "edges; max depth", max(depths), "max Pareto size", widest,
          dict(counts), "edge SHA256", digest, flush=True)
    return False

if search(small, 85) is not True:
    search(large, 85)
```
