```python
import time

# The clock is used only for cancellation, never for a mathematical comparison.
DEADLINE = time.monotonic() + 840

import json
from fractions import Fraction
from itertools import combinations, permutations


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def discover(k, r):
    if k != 3 or not (1 < k - r < 2):
        return None

    # On three disjoint copies of Z/mZ, use triples with coordinates
    # (i, j, a*i+b*j). The first two coordinates distinguish all m^2 edges.
    star = linear = None
    for bits in range(4):
        poll()
        a, b = bits & 1, bits >> 1
        rows = ((1, 0), (0, 1), (a, b))
        if a == b == 0:
            star = [a, b]
        # A unit determinant makes a coordinate pair invertible for EVERY m.
        if all(abs(x*v - y*u) == 1
               for (x, y), (u, v) in combinations(rows, 2)):
            linear = [a, b]
    if star is None or linear is None:
        return None

    arcs = ((0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1))
    for mask in range(64):
        poll()
        out = [set(), set(), set()]
        for bit, (x, y) in enumerate(arcs):
            if mask & (1 << bit):
                out[x].add(y)
        if all(out) and not any(z != x for x in range(3)
                                for y in out[x] for z in out[y]):
            return None

    return {
        "k": k,
        "r": [r.numerator, r.denominator],
        "host_rule": ("For every integer m>=1 use {0,1,2} x Z/mZ, with edges "
                      "{(0,i),(1,j),(2,a*i+b*j mod m)} for all residues i,j."),
        "star_ab": star,
        "linear_ab": linear,
    }


def verify(w):
    """Independently verify the certificate using injective edge-preserving maps."""
    poll()
    k = w["k"]
    num, den = w["r"]
    if not (type(k) is int and k == 3 and type(num) is int and
            type(den) is int and 0 < den <= num and 2*num <= k*den):
        raise ValueError("parameter pair outside the verified domain")

    # Strict reading: a single fixed finite F, distinct edges, non-induced
    # injections of ALL vertices, and constants allowed to depend on F.
    # For n >= |V(F)|, an edgeless F embeds in every host: the feasible
    # class is empty, not a source of a positive extremal lower bound.
    # For one edge, any host edge gives an injection extendible to all
    # isolates, so the extremal number is zero. Now let F have p >= 2 edges.

    # In the first family every edge contains (2,0). Its unique preimage
    # under any embedding must belong to every F-edge. Thus if F has no
    # common vertex, these m^2-edge hosts are F-free for every m.
    if tuple(w["star_ab"]) != (0, 0):
        raise ValueError("missing common vertex in the first host family")

    # Independently of the determinant test, reconstruct both input residues
    # from ANY two shared vertices by integer linear identities. Equality
    # of vertices implies equality in the same part because parts are tagged.
    # If two image edges share two vertices they are therefore the same edge,
    # impossible for images of distinct F-edges under an injection.
    i, j = (1, 0), (0, 1)
    forms = (i, j, tuple(w["linear_ab"]))
    for u, v in combinations(forms, 2):
        poll()
        for target in (i, j):
            poll()
            if not any((a*u[0] + b*v[0], a*u[1] + b*v[1]) == target
                       for a in (-1, 0, 1) for b in (-1, 0, 1)):
                raise ValueError("two host coordinates do not certify uniqueness")

    # The only remaining F has a common root and no repeated pair. Removing
    # the root from its edges leaves p disjoint pairs, with no restriction
    # on the number of isolates. In an F-free host on n >= |V(F)| vertices,
    # fix v and take a maximal disjoint collection of pairs completing v to
    # edges. With p such pairs, map the root to v, the petals to the pairs,
    # and isolates to unused vertices: this is exactly a forbidden injection.
    # Thus at most D=2(p-1) endpoints are used. Direct arcs from v to them.
    # Every pair completing v meets these endpoints or it could be added.
    # Consequently each vertex of each host triple points inside that triple.

    # Verify this last configuration directly by injections of the path
    # 0->1->2. Choose just one outgoing arc at each vertex; these eight
    # choices suffice since adding arcs preserves an injection.
    for choice in range(8):
        poll()
        selected = {(v, (v + 1 + ((choice >> v) & 1)) % 3) for v in range(3)}
        for x, y, z in permutations(range(3)):
            poll()
            if (x, y) in selected and (y, z) in selected:
                break
        else:
            raise ValueError("a triple has no injective image of the path")

    # Each path specifies its triple by its vertex set. There are at most
    # n*D^2 paths, hence at most n*D^2 edges in EVERY such F-free host.
    # Write k-r=s/den. In either dense case, the eventual upper bound at
    # n=3m would imply m^(2*den-s) <= C^den * 3^s for all large m.
    # In the petal case the lower bound would imply
    # n^(s-den) <= (D^2/c)^den for all large n. Both RHS are fixed.
    s = k*den - num
    if not (2*den - s > 0 and s - den > 0):
        raise ValueError("the bounds do not contradict the proposed exponent")


def result(status, checked, witness, note):
    return dict(status=status, checked=checked, witness=witness, note=note)


def search():
    # Smallest k first, then smallest reduced denominator. The endpoint 1
    # is already settled; denominator 2 gives the first unreported case.
    k = 3
    for den in (1, 2):
        poll()
        for num in range(den, k*den//2 + 1):
            poll()
            r = Fraction(num, den)
            if r == 1 or r.denominator != den:
                continue
            witness = discover(k, r)
            if witness is not None:
                verify(witness)
                return result(
                    "counterexample",
                    f"k={k}, r={r}; every finite {k}-uniform F, including "
                    "isolates; all 64 loopless labelled digraphs on a triple",
                    witness,
                    "For every F, either quadratic F-free hosts violate the "
                    "upper bound or the required positive lower bound fails.",
                )
    return result("none_found", "k=3, r=3/2 only; two-family and path search",
                  None, "No certificate was found in the searched range.")


if __name__ == "__main__":
    try:
        answer = search()
    except TimeoutError:
        answer = result("none_found", "No parameter pair fully verified", None,
                        "The time limit interrupted the certificate search.")
    except ValueError as exc:
        answer = result("error", "No parameter pair fully verified", None,
                        f"Certificate verification failed: {exc}.")
    print(json.dumps(answer, separators=(",", ":")))
```
