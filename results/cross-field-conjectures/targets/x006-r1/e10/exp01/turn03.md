```python
from collections import Counter, deque
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json

V = (0, 1, 2, 5)
C = tuple(product((-1, 1), V, V))

# Independent replay: compute transitions from actual labeled ownership masks,
# not the pooled B bound or the D,Q transition formulas.
@lru_cache(12000)
def menu(n, row):
    out = []
    for mask in range(1 << len(row)):
        total = own = repair = 0
        for t, u in enumerate(row):
            total += u
            if mask >> t & 1:
                own += u
                repair = max(repair, -u)
            else:
                repair = max(repair, u)
            if n*(own+repair) < total:
                out.append(None)
                break
        else:
            d = total - n*own
            out.append((d, d-n*repair))
    return tuple(out)

def tables(n, w):
    s = tuple(C[c][0] for c in w)
    return (menu(n, tuple(v*C[c][1] for v, c in zip(s, w))),
            menu(n, tuple(v*C[c][2] for v, c in zip(s, w))),
            menu(n, s))

def expanded_mask_unions(n, w):
    x, y, p = tables(n, w)
    full = (1 << len(w))-1
    unions = {0}
    sizes = [1]
    for tab in (x, y)+(p,)*(n-2):
        good = [i for i, v in enumerate(tab) if v is not None]
        unions = {a | b for a in unions for b in good if not (a & b)}
        sizes.append(len(unions))
    print("Independent expanded-mask union sizes:", sizes,
          "full mask reached:", full in unions, flush=True)
    return full in unions

def state(tabs, masks):
    x, y, p = tabs
    a, b = x[masks[0]], y[masks[1]]
    if a is None or b is None:
        return None
    ds = []
    for m in masks[2:]:
        v = p[m]
        if v is None:
            return None
        ds.append(v[0])
    return tuple(sorted(ds, reverse=True))+a+b

def successors(n, w, R, maps, c):
    word = w+(c,)
    tabs = tables(n, word)
    h = 1 << len(w)
    goods = sum(1 << t for t, j in enumerate(w) if C[j][0] == 1)
    s = C[c][0]
    out = {}
    for i, z in enumerate(R):
        ms = maps[z]
        def pool_rank(j):
            return s*(2*(ms[j] & goods).bit_count()-ms[j].bit_count())
        pooled = min(range(2, n), key=pool_rank)
        for action, j in enumerate((0, 1, pooled)):
            mt = ms[:j]+(ms[j] | h,)+ms[j+1:]
            dest = state(tabs, mt)
            if dest is not None:
                out.setdefault(dest, (mt, i, action))
    return out

# Query a finite state list for all componentwise no-larger witnesses.
def lower_index(states):
    indices = []
    for col in zip(*states):
        groups = {}
        for i, v in enumerate(col):
            groups[v] = groups.get(v, 0) | 1 << i
        lo, hi = min(groups), max(groups)
        acc, vals = 0, []
        for v in range(lo, hi+1):
            acc |= groups.get(v, 0)
            vals.append(acc)
        indices.append((lo, hi, vals))
    full = (1 << len(states))-1
    @lru_cache(2048)
    def lower(z):
        bits = full
        for v, (lo, hi, vals) in zip(z, indices):
            if v < lo:
                return 0
            if v < hi:
                bits &= vals[v-lo]
                if not bits:
                    return 0
        return bits
    return lower

def minimal(out):
    Z = tuple(sorted(out))
    lower = lower_index(Z)
    return tuple(z for i, z in enumerate(Z) if not lower(z) & ((1 << i)-1))

def run(n):
    zero = (0,)*(n+2)
    root = (zero,)
    refs, todo = {}, deque()
    serial = 0
    def insert(w, Z, maps):
        nonlocal serial
        R = tuple(sorted(Z, key=lambda z: (sum(z), z)))
        refs[serial] = w, R, maps, lower_index(R)
        todo.append(serial)
        serial += 1
    insert((), root, {zero: (0,)*n})

    while todo:
        i = todo.popleft()
        if i not in refs:
            continue
        w, R, maps, _ = refs[i]
        for c in range(len(C)):
            out = successors(n, w, R, maps, c)
            if not out:
                word = w+(c,)
                print("Empty replay frontier:", n, [C[j] for j in word], flush=True)
                sat = expanded_mask_unions(n, word)
                raise SystemExit("Replay inconsistency" if sat else "Certified counterexample")
            T = minimal(out)
            lower = lower_index(T)
            if any(all(lower(z) for z in old) for _, old, _, _ in refs.values()):
                continue
            retire = [j for j, (_, _, _, oldlower) in refs.items()
                      if all(oldlower(z) for z in T)]
            for j in retire:
                del refs[j]
            insert(w+(c,), T, {z: out[z][0] for z in T})
            if i in retire:
                break

    # Discard the generation/retirement logic. Check closure of just the final
    # list, including initialization and every live reference/column pair.
    live = sorted(refs.values(), key=lambda r: (len(r[0]), r[0]))
    starts = [i for i, (_, R, _, _) in enumerate(live)
              if all(all(a <= b for a, b in zip(zero, z)) for z in R)]
    assert starts
    digest = sha256()
    def commit(record):
        digest.update((json.dumps(record, separators=(",", ":"))+"\n").encode())
    commit([n, list(C), starts[0]])
    for w, R, maps, _ in live:
        tabs = tables(n, w)
        full = (1 << len(w))-1
        for z in R:
            ms = maps[z]
            assert sum(ms) == full and sum(m.bit_count() for m in ms) == len(w)
            assert all(not (a & b) for j, a in enumerate(ms) for b in ms[:j])
            assert state(tabs, ms) == z
        commit([w, R])

    edges = witnesses = 0
    actions = Counter()
    for i, (w, R, maps, _) in enumerate(live):
        for c in range(len(C)):
            out = successors(n, w, R, maps, c)
            Z = tuple(sorted(out))
            lower = lower_index(Z)
            for j, (_, target, _, _) in enumerate(live):
                if all(lower(z) for z in target):
                    break
            else:
                raise AssertionError(("uncovered final transition", n, w, C[c]))
            cert = []
            for z in target:
                bits = lower(z)
                zz = Z[(bits & -bits).bit_length()-1]
                assert all(a <= b for a, b in zip(zz, z))
                _, pred, action = out[zz]
                cert.append([pred, action])
                actions[action] += 1
            commit([i, c, j, cert])
            edges += 1
            witnesses += len(cert)
    print("n", n, "generated", serial, "live", len(live),
          "depth histogram", sorted(Counter(len(w) for w, *_ in live).items()),
          "initial covered reference", starts[0],
          "verified live transitions", edges, "state witnesses", witnesses,
          "actions (row1,row2,pool)", [actions[i] for i in range(3)],
          "certificate sha256", digest.hexdigest(), flush=True)
    menu.cache_clear()

for n in (4, 5, 6):
    run(n)
```
