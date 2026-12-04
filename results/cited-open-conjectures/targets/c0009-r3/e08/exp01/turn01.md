```python
from itertools import combinations
from collections import Counter
import json
import tempfile

# Bit t represents word t. Anchor 0 is v; anchors 1,...,d are its
# blue neighbors in circular order after v. Cut c puts anchor c first.
def ballot_words(u, w):
    out = []
    for pos in combinations(range(u + w), u):
        letters = ["W"] * (u + w)
        for i in pos:
            letters[i] = "U"
        clique = u  # prefix W's plus suffix U's
        for letter in letters:
            clique += 1 if letter == "W" else -1
            if clique > 7:
                break
        else:
            out.append("".join(letters))
    return out

def bad_dp(e):
    # L[i,j], R[i,j]: words admitting a red alternating traversal of
    # the current length beginning i,j or j,i, with all later ranks inside.
    n = len(e)
    L = R = e
    for length in range(3, 9):
        A = [[0] * n for _ in range(n)]
        B = [[0] * n for _ in range(n)]
        for j in range(length - 1, n):
            acc = 0
            for i in range(j - length + 1, -1, -1):
                acc |= R[i + 1][j]
                A[i][j] = e[i][j] & acc
        for i in range(n - length + 1):
            acc = 0
            for j in range(i + length - 1, n):
                acc |= L[i][j - 1]
                B[i][j] = e[i][j] & acc
        L, R = A, B
    bad = 0
    for i, j in combinations(range(n), 2):
        bad |= L[i][j] | R[i][j]
    return bad

def bad_direct(e, full):
    paths = [(0, 7, 1, 6, 2, 5, 3, 4), (7, 0, 6, 1, 5, 2, 4, 3)]
    result = [0, 0]
    for s in combinations(range(len(e)), 8):
        for k, path in enumerate(paths):
            mask = full
            last = s[path[0]]
            for rank in path[1:]:
                nxt = s[rank]
                mask &= e[last][nxt]
                if not mask:
                    break
                last = nxt
            result[k] |= mask
    return result

records = []
for u, w in [(7, 7), (7, 6), (6, 7)]:
    words = ballot_words(u, w)
    assert len(words) == 429
    d = u + w
    m = d + 1
    full = (1 << len(words)) - 1
    U = [0] + [sum(1 << t for t, word in enumerate(words) if word[i] == "U")
               for i in range(d)]
    red = [[0] * m for _ in range(m)]
    for i, j in combinations(range(1, m), 2):
        red[i][j] = red[j][i] = full ^ (U[i] & (full ^ U[j]))

    by_cut = []
    gap_hist = Counter()
    ordinary_only = reflected_only = both = 0
    for c in range(m):
        order = list(range(c, m)) + list(range(c))
        e = [[red[i][j] for j in order] for i in order]
        a, b = bad_direct(e, full)
        assert bad_dp(e) == a | b
        ordinary_only += (a & ~b).bit_count()
        reflected_only += (b & ~a).bit_count()
        both += (a & b).bit_count()
        live = full ^ (a | b)
        by_cut.append(live.bit_count())
        if not live:
            continue

        # Exact necessary placement filter for one of the 23-d outsiders x.
        # If x has blue neighbors i before x and j after x in the circular
        # list starting after v, then v,i,x,j has a blue perimeter.
        # Thus all its blue anchor neighbors lie on one side, not necessarily
        # filling that side. No potentially blue edge is forced blue here.
        options = [[] for _ in words]
        for gap in range(m + 1):
            successor = order[gap % m]
            preceding = successor - 1 if successor else d
            seq = order[:gap] + [-1] + order[gap:]
            for side in ("prefix", "suffix"):
                def edge(i, j):
                    if i != -1 and j != -1:
                        return red[i][j]
                    other = j if i == -1 else i
                    if other == -1:
                        return 0
                    if other == 0:
                        return full
                    allowed = (other <= preceding) == (side == "prefix")
                    return 0 if allowed else full

                ex = [[edge(i, j) for j in seq] for i in seq]
                ok = live & ~bad_dp(ex)
                while ok:
                    bit = ok & -ok
                    options[bit.bit_length() - 1].append((gap, side))
                    ok ^= bit
        for t, word in enumerate(words):
            if (live >> t) & 1:
                opts = options[t]
                gap_hist[len({g for g, _ in opts})] += 1
                records.append(dict(word=word, cut=c, options=opts))

    print(f"(U,W)=({u},{w}): {len(words)} words, {m * len(words)} branches")
    print("forced-red rejections (ordinary only, reflected only, both):",
          ordinary_only, reflected_only, both)
    print("survivors by cut:", by_cut, "total:", sum(by_cut))
    print("distinct feasible one-outsider gaps -> branches:", sorted(gap_hist.items()),
          flush=True)

with tempfile.NamedTemporaryFile(mode="w", prefix="p8c4-anchor-", suffix=".json",
                                 delete=False) as f:
    json.dump(records, f, separators=(",", ":"))
    print("SAT branch data:", f.name)
print("Total branches:", 429 * (15 + 14 + 14),
      "surviving the anchor test:", len(records),
      "also admitting one outsider:", sum(bool(r["options"]) for r in records))
```
