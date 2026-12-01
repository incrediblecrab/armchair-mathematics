```python
import json
from itertools import combinations

WITNESS = json.loads(r'''{
  "n": 11,
  "h": 6,
  "code_ranges_by_block_count": {
    "5": [[1022, 1022], [991, 991], [511, 511], [1019, 1019]],
    "4": [[25, 25], [11, 11], [7, 7], [15, 15], [58, 58], [57, 57]],
    "3": [[0, 0]]
  },
  "decoding": "For each block count m and code in its inclusive ranges, choose 0<=r[0]<...<r[m]<=n. Start every member with {1,...,r[0]}. Block j is {r[j]+1,...,r[j+1]} for 0<=j<m. For each 0<=u<2^m add one member containing exactly the additional blocks indexed by set bits of u, provided that for every such bit j, u contains all bits of (code >> (j*(j-1)//2)) & ((1<<j)-1). Use families of size h+1 through 2h. These templates cover every balanced rank allocation in at least one colour."
}''')


def decoded_families(w):
    n = w["n"]
    for key, ranges in w["code_ranges_by_block_count"].items():
        m = int(key)
        for lo, hi in ranges:
            for code in range(lo, hi + 1):
                required = [
                    (code >> (j * (j - 1) // 2)) & ((1 << j) - 1)
                    for j in range(m)
                ]
                allowed = [
                    u for u in range(1 << m)
                    if all((u & req) == req for j, req in enumerate(required)
                           if u & (1 << j))
                ]
                for r in combinations(range(n + 1), m + 1):
                    # Bit i represents element i+1, so [a+1,b] has mask 2^b-2^a.
                    blocks = [(1 << b) - (1 << a) for a, b in zip(r, r[1:])]
                    family = set()
                    for u in allowed:
                        member = (1 << r[0]) - 1
                        for j, block in enumerate(blocks):
                            if u & (1 << j):
                                member |= block
                        family.add(member)
                    yield family


def check(w):
    n = w["n"]
    h = (n + 2) // 2
    if n < 1 or w["h"] != h or n + 1 != 2 * h:
        return False, "The parameters do not justify the balanced-rank reduction."

    supports = set()
    for family in decoded_families(w):
        if not h < len(family) <= 2 * h:
            continue
        if not all((a | b) in family and (a & b) in family
                   for a, b in combinations(family, 2)):
            continue
        support = 0
        for member in family:
            support |= 1 << bin(member).count("1")
        supports.add(support)

    # Every nonempty subfamily of a chain is closed under union and intersection.
    # Thus avoiding a monochromatic (h+1)-chain forces exactly h reds on every
    # maximal chain, since each maximal chain has n+1 = 2h members.
    # Two k-sets differing by one exchange lie on maximal chains identical
    # except at rank k: use a common chain up to their intersection and another
    # from their union onward. Equal red counts force those k-sets to agree in
    # colour. Exchanges connect every rank, so exactly h entire ranks are red.
    for red_ranks in combinations(range(n + 1), h):
        red = sum(1 << k for k in red_ranks)
        if not any((support & red) in (0, support) for support in supports):
            return False, f"The verified families miss the colouring with red ranks {list(red_ranks)}."

    return True, (
        f"At n={n}, avoiding a monochromatic chain of size {h + 1} forces a "
        f"balanced rank colouring, and every such colouring contains a verified "
        f"monochromatic sublattice of size greater than {h}."
    )


if __name__ == "__main__":
    refutes, reason = check(WITNESS)
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
