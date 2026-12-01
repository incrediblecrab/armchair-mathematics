```python
import json
import time
from itertools import combinations

DEADLINE = time.monotonic() + 840


class DeadlineReached(Exception):
    pass


class VerificationError(Exception):
    pass


def check_time():
    if time.monotonic() >= DEADLINE:
        raise DeadlineReached


def exchange_failure(positions, mask_count):
    for a in range(mask_count):
        check_time()
        containing_a = tuple(p for p in positions if (a & p) == a)
        if not containing_a:
            continue
        size_a = bin(a).count("1")
        for b in range(mask_count):
            check_time()
            if bin(b).count("1") <= size_a:
                continue
            if not any((b & p) == b for p in positions):
                continue
            # An augmentation exists iff a position containing A meets B \ A.
            if not any(p & (b & ~a) for p in containing_a):
                return a, b
    return None


def dominating_position(n, edges, positions):
    # A position connects the ends of every switch edge iff it crosses
    # every vertex cut crossed by any switch edge.
    for i, p in enumerate(positions):
        check_time()
        for side in range(1 << n):
            check_time()
            crossing = sum(1 << j for j, (u, v) in enumerate(edges)
                           if ((side >> u) ^ (side >> v)) & 1)
            if not (p & crossing) and any(q & crossing for q in positions):
                break
        else:
            return i
    return None


def verify_candidate(n, edges, masks, failure, chosen):
    # Independent check: literal edge sets for exchange, paths rather than cuts
    # for domination. No enumeration of instances or bound on the copy count.
    def decode(mask):
        return {edge for j, edge in enumerate(edges) if mask & (1 << j)}

    positions = [decode(mask) for mask in masks]
    a, b = map(decode, failure)

    def independent(s):
        return any(s <= p for p in positions)

    if not (independent(a) and independent(b) and len(a) < len(b)):
        raise VerificationError("invalid exchange hypotheses")
    for e in b - a:
        check_time()
        if independent(a | {e}):
            raise VerificationError("an exchange augmentation exists")

    adj = [[] for _ in range(n)]
    for u, v in positions[chosen]:
        check_time()
        adj[u].append(v)
        adj[v].append(u)
    for u, v in set().union(*positions):
        check_time()
        seen, stack = {u}, [u]
        while stack and v not in seen:
            check_time()
            for w in adj[stack.pop()]:
                check_time()
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if v not in seen:
            raise VerificationError("a switch edge has no replacement path")

    # In any relabelled copy each lost edge can now be replaced by its path.
    # This preserves connectivity for arbitrary overlaps and arbitrarily many
    # copies. Conversely, choosing the dominating positions is itself legal.
    # Finding such a position per copy and testing the union is polynomial.
    return [sorted(positions[chosen])] + [
        sorted(p) for j, p in enumerate(positions) if j != chosen
    ]


def main():
    checked = failures = dominated = 0
    example = None
    status, stop = "none_found", "complete"
    try:
        # Take "list" literally: include repeated positions and empty edge
        # sets, but not a zero-length position list. Keep isolated vertices.
        # The three-vertex range includes triangle supports, not only stars.
        for n in range(4):
            check_time()
            edges = tuple(combinations(range(n), 2))
            base = 1 << len(edges)
            for k in (1, 2):
                check_time()
                for index in range(base ** k):
                    check_time()
                    positions = (index,) if k == 1 else divmod(index, base)
                    failure = exchange_failure(positions, base)
                    if failure is not None:
                        chosen = dominating_position(n, edges, positions)
                        if chosen is not None:
                            verified = verify_candidate(n, edges, positions,
                                                        failure, chosen)
                            if example is None:
                                example = n, verified
                            dominated += 1
                        failures += 1
                    checked += 1
    except DeadlineReached:
        stop = "deadline reached"
    except VerificationError as exc:
        status, stop = "error", "verification stopped"
        note = f"Independent verification failed: {exc}."

    # Strict reading: NP-complete does NOT mean "not in P". A yes certificate
    # lists one position index per switch; connectivity is checked in polynomial
    # time. With zero switches, one vertex is a valid YES and two vertices a
    # valid NO. If P=NP, any NP language reduces by deciding it and outputting
    # one of these two instances. Conversely, NP-hardness of a problem in P
    # implies P=NP. Thus a verified easy nonmatroid type is only a conditional
    # refutation; no finite list of failed reductions establishes non-hardness.
    if status != "error":
        if example is None:
            note = "No nonmatroid type with a dominating position was found in the completed prefix."
        else:
            n, positions = example
            display = json.dumps(positions, separators=(",", ":"))
            note = (f"On V=range({n}), the singleton type {display} fails exchange "
                    "but choosing its first displayed position in every copy decides "
                    "connectivity in P, so it refutes the hard side if and only if P != NP.")

    print(json.dumps({
        "status": status,
        "checked": (f"First {checked} singleton-family presentations ordered by "
                    "n=0..3, then list length k=1..2, then lexicographically by "
                    "the k masks in [0,2^binom(n,2)), with bit j indexing the "
                    "zero-based j-th lexicographic vertex pair on range(n); "
                    f"{failures} exchange failures, {dominated} of those with "
                    f"independently verified domination; {stop}"),
        "witness": None,
        "note": note,
    }))


if __name__ == "__main__":
    main()
```
