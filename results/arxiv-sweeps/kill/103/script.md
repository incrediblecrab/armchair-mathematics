```python
import itertools
import json
import time

DEADLINE = time.monotonic() + 870  # Leave time to report; graph arithmetic is exact.


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def has_partition(n, p, steps):
    def closes(block):
        return all((block[i] - block[i - 1]) % n in steps
                   for i in range(len(block)))

    # Concatenating the two cyclic orderings gives a permutation, and conversely.
    for order in itertools.permutations(range(n)):
        check_time()
        if closes(order[:p]) and closes(order[p:]):
            return True
    return False


def verify(w):
    c, r, p = w["c"], w["r"], w["p"]
    if not all(type(x) is int for x in (c, r, p)) or c < 5 or r != 1:
        raise ValueError("Invalid parameters for the singleton-class witness encoding.")
    n = c * r
    if not 3 <= p <= n - 3:
        raise ValueError("The proposed cycle size is outside the stated range.")
    if not all(type(d) is int and 0 < d < n for d in w["steps"]):
        raise ValueError("The witness contains an invalid step residue.")

    # Rebuild outgoing edges by translation, independently of closes().
    out = []
    for u in range(n):
        check_time()
        out.append({(u + d) % n for d in w["steps"]})
    for u in range(n):
        check_time()
        if u in out[u]:
            raise ValueError("There is an edge inside a singleton class.")
        for v in range(u + 1, n):
            if (v in out[u]) == (u in out[v]):
                raise ValueError("A cross-class pair does not have exactly one direction.")
        indegree = sum(u in row for row in out)
        if indegree != len(out[u]) or 2 * indegree != (c - 1) * r:
            raise ValueError("A vertex does not have the required degrees.")

    def cycle_count(block):
        count = 0
        # Fix the first vertex to remove rotations, but do not identify reversals.
        for tail in itertools.permutations(block[1:]):
            check_time()
            prev = block[0]
            for v in tail:
                if v not in out[prev]:
                    break
                prev = v
            else:
                count += int(block[0] in out[prev])
        return count

    subsets = left_cycles = complementary_cycles = 0
    for left in itertools.combinations(range(n), p):
        check_time()
        subsets += 1
        k = cycle_count(left)
        if k:
            left_cycles += k
            right = tuple(v for v in range(n) if v not in left)
            complementary_cycles += cycle_count(right)
    if complementary_cycles:
        raise ValueError("Independent verification found a valid cycle partition.")
    return subsets, left_cycles, complementary_cycles


def main():
    done = 0

    def result(status, note, witness=None):
        checked = (
            "All n<7 are vacuous: n<5 is impossible, n=5 has no p, and n=6 "
            "requires (c,r)=(6,1) with nonintegral degree. At (c,r)=(7,1), "
            f"fully decided p=3 and p=4 (by exchanging parts) for the first {done} "
            "step sets {1,a,b} modulo 7 in nested order a=(2,5), b=(3,4), "
            "with b varying fastest."
        )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    # Strict reading: r=1 is allowed, and a cyclic ordering need not be chordless.
    # Start at the smallest nonvacuous order. Choosing one step from each
    # opposite pair gives a regular tournament; fixing +1 selects a search family.
    try:
        for a in (2, 5):
            check_time()
            for b in (3, 4):
                check_time()
                steps = [1, a, b]
                if has_partition(7, 3, steps):
                    done += 1
                    continue
                witness = {
                    "c": 7, "r": 1, "p": 3, "steps": steps,
                    "encoding": "Singleton classes {u} for 0 <= u < c; "
                                "u -> v iff (v-u) mod c is in steps."
                }
                triples, triangles, fours = verify(witness)
                done += 1
                return result(
                    "counterexample",
                    f"Direct verification found {triangles} directed triangles among "
                    f"all {triples} triples and {fours} complementary directed 4-cycles.",
                    witness,
                )
    except TimeoutError:
        return result("none_found", "The time budget expired before another case was decided.")
    except ValueError as exc:
        return result("error", str(exc))
    return result("none_found", "Every graph in the stated search family admitted the partition.")


if __name__ == "__main__":
    print(json.dumps(main()))
```
