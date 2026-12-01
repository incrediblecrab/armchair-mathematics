```python
import json
import time

DEADLINE = time.monotonic() + 870


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def span(*args):
    for i in range(*args):
        tick()
        yield i


def require(condition, message):
    if not condition:
        raise ValueError(message)


# W = (D_infinity)^d. Use k disjoint Klein bottle blocks on successive
# pairs of axes and translation circles on the remaining axes. Their index
# is 2^d. These are beyond the reported commutator case: each contains a
# translation by 2, whereas commutators translate by multiples of 4.
def cases():
    for d in span(1, 5):
        for k in span(d // 2 + 1):
            yield d, k


def character_square_nonzero(block_size, slot):
    # For a degree-one mod-2 character, its cup square is the Bockstein
    # for Z/2 -> Z/4 -> Z/2. It vanishes exactly when the character lifts.
    # A circle has one free generator; a Klein block has g b g^-1 = b^-1,
    # imposing precisely 2*image(b) = 0 on a homomorphism to Z/4.
    for x in span(4):
        if x % 2 != int(slot == 0):
            continue
        if block_size == 1:
            return False
        for y in span(4):
            if y % 2 == int(slot == 1) and (2 * y) % 4 == 0:
                return False
    return True


def search_case(d, k):
    chars = []
    for i in span(d):
        size = 2 if i < 2 * k else 1
        slot = i % size
        chars.append((i - slot, character_square_nonzero(size, slot)))

    # Over F2, (a x b)^2 = a^2 x b^2, nonzero by Kunneth exactly when
    # both squares are nonzero. A negative test is not a proof of splitting.
    hit = None
    for i in span(d):
        for j in span(i + 1, d):
            if chars[i][0] != chars[j][0] and chars[i][1] and chars[j][1]:
                if hit is None:
                    hit = (i, j)
    return hit


def make_witness(d, k, axes):
    generators = []
    for i in span(d):
        mask = 1 << (i + 1) if i < 2 * k and i % 2 == 0 else 0
        generators.append([mask, [2 * int(i == j) for j in range(d)]])
    return {
        "d": d,
        "flag_complex": {
            "vertices": list(range(2 * d)),
            "missing_edges": [[2 * i, 2 * i + 1] for i in range(d)],
        },
        "W_action": "Vertex 2*i+b reflects x_i to 2*b-x_i and fixes the other coordinates.",
        "H_generators": generators,
        "affine_encoding": "[m,t] sends x_i to (-1)^((m>>i)&1)*x_i+t_i, with zero-based axes.",
        "index": 1 << d,
        "BH": "Orbit space of R^d under the listed generators.",
        "square_axes": list(axes),
        "class": "For square_axes [r,s], take phi_r cup phi_s where phi_i([m,t])=(t_i/2) mod 2.",
    }


def verify(w):
    # Independent verifier: use the actual affine maps and the normalized
    # bar definition of BH, not a Bockstein or product cohomology calculation.
    d = w["d"]
    require(1 <= d <= 4, "unexpected dimension")
    L = w["flag_complex"]
    require(L["vertices"] == list(range(2 * d)), "incorrect vertex set")
    require(L["missing_edges"] == [[2 * i, 2 * i + 1] for i in range(d)],
            "graph does not present the specified reflection product")
    missing = {tuple(edge) for edge in L["missing_edges"]}

    # Read "every" literally, including the empty vertex subset. Its
    # simplicial suspension is S^0. A universal vertex gives a cone (the
    # empty wedge up to homotopy); a perfect matching of nonedges gives
    # a join of two-point sets, hence a sphere. Flagness is by definition.
    for mask in span(1 << (2 * d)):
        vertices = [i for i in range(2 * d) if mask & (1 << i)]
        degrees = [sum((min(i, j), max(i, j)) in missing for j in vertices)
                   for i in vertices]
        require(not degrees or 0 in degrees or all(n == 1 for n in degrees),
                "uncertified full subcomplex")

    G = [(m, tuple(t)) for m, t in w["H_generators"]]
    require(len(G) == d, "incorrect generator count")
    owner = {}
    for i, (m, t) in enumerate(G):
        tick()
        require(t == tuple(2 * int(i == j) for j in range(d)),
                "incorrect translation part")
        if m:
            j = m.bit_length() - 1
            require(0 <= j < d and m == 1 << j and j != i and j not in owner,
                    "invalid glide reflection")
            owner[j] = i
    require(all(G[j][0] == 0 for j in owner), "glide blocks overlap")

    # The two reflections on each axis generate exactly all signs and even
    # shifts there (alternating even words translate, odd words reflect).
    # In H the sign on a flipped axis j is determined by the parity of the
    # half-shift on owner[j], an axis never flipped. Every half-shift vector
    # occurs: put powers of plain translations on the left of glide powers.
    # Thus every W element factors uniquely as h times a pure sign matrix.
    # A nonzero glide-axis shift makes h infinite order; if all such shifts
    # vanish, h is a pure translation. This proves torsion-freeness. The
    # action is free and proper, and the unit grid has finite quotient, so
    # H\R^d is a finite CW model with contractible universal cover.
    require(w["index"] == 2 ** d, "incorrect coset count")

    r, s = w["square_axes"]
    require(r != s and r in owner and s in owner, "invalid character axes")
    identity = (0, (0,) * d)

    def multiply(a, b):
        m, t = a
        n, u = b
        return (m ^ n, tuple(t[i] + (-u[i] if m & (1 << i) else u[i])
                             for i in range(d)))

    def rho(a):
        # This is a homomorphism to F2^2 on all of W: shifts are even
        # and either sign acts trivially on half-shifts modulo two.
        t = a[1]
        return ((t[r] // 2) & 1) | (((t[s] // 2) & 1) << 1)

    def c(a, b):
        return (a & 1) & ((b >> 1) & 1)

    # Check the full bar cocycle identity on the quotient through which c
    # factors, not merely on a sample of group elements.
    for a in span(4):
        for b in span(4):
            for e in span(4):
                require((c(b, e) ^ c(a ^ b, e) ^ c(a, b ^ e) ^ c(a, b)) == 0,
                        "nonzero coboundary")

    def triangles(j):
        g, b = G[owner[j]], G[j]
        inv = (0, tuple(-x for x in b[1]))
        require(multiply(b, inv) == identity and multiply(g, b) == multiply(inv, g),
                "affine relation failed")
        return ((g, b), (inv, g), (b, inv))

    left, right = triangles(r), triangles(s)

    def four_chain():
        # Stream the (2,2)-shuffles; no product chain or shuffle set is stored.
        for p in left:
            for q in right:
                for i in span(4):
                    for j in span(i + 1, 4):
                        u, v = iter(p), iter(q)
                        yield tuple(next(u) if h == i or h == j else next(v)
                                    for h in range(4))

    def boundary():
        for z in four_chain():
            yield z[1:]
            yield z[:-1]
            for i in span(3):
                g = multiply(z[i], z[i + 1])
                if g != identity:  # Degenerate faces vanish in normalized chains.
                    yield z[:i] + (g,) + z[i + 2:]

    # Directly check the coefficient of every occurring boundary face.
    # Replaying this tiny stream avoids keeping even a boundary catalogue.
    for face in boundary():
        tick()
        parity = 0
        for other in boundary():
            tick()
            parity ^= int(other == face)
        require(parity == 0, "four-chain has nonzero boundary")

    pairing = 0
    for z in four_chain():
        require(identity not in z, "degenerate four-simplex")
        a, b, e, f = map(rho, z)
        pairing ^= c(a, b) & c(e, f)  # Alexander-Whitney cup square.
    require(pairing == 1, "cup square did not pair oddly with the cycle")

    # The bar realization and the finite quotient above are both K(H,1)'s.
    # In degree two this square is Sq^2. It commutes with suspension, so
    # no finite suspension can kill it. By universal coefficients a Moore
    # space has reduced mod-2 cohomology in at most two adjacent degrees.
    # Sq^2 is therefore zero on each summand, and by restriction on a wedge.


def main():
    last = None
    witness = None
    status = "none_found"
    note = "No tested class yielded a verified obstruction."
    try:
        # Increasing index first, then fewer glide blocks at equal index.
        for d, k in cases():
            axes = search_case(d, k)
            last = (d, k)
            if axes is not None:
                candidate = make_witness(d, k, axes)
                verify(candidate)
                witness = candidate
                status = "counterexample"
                note = "The verified nonzero Sq^2 rules out a Moore wedge after any finite number of suspensions."
                break
    except TimeLimit:
        note = "The wall-time guard stopped the search before a witness was verified."
    except Exception as exc:
        status = "error"
        note = f"{type(exc).__name__}: {exc}."

    checked = "No complete cases."
    if last is not None:
        checked = (
            f"Complete lexicographic prefix through (d,k)={last} of "
            "1<=d<=4, 0<=k<=floor(d/2): flag joins of d two-point sets, "
            "Klein blocks on the first k successive axis pairs and translation "
            "circles elsewhere; tested cup squares of products of all pairs of "
            "standard mod-2 generator characters from distinct blocks."
        )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
