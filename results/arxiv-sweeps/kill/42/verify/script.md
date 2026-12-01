```python
"""Run with: python3 checker.py < witness.json"""

import base64
import json
import sys
import zlib
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations
from math import comb


N = 4
ID = tuple(range(N))
H = N * (N - 1) // 2
CHART_LEN = 2 * H
EDGES = (tuple((i + 1, i) for i in range(N - 1))
         + tuple((i, i + 1) for i in range(N - 1)))


class InvalidWitness(Exception):
    pass


def swap(word, i):
    return word[:i] + word[i:i + 2][::-1] + word[i + 2:]


def length(p):
    return sum(a > b for a, b in combinations(p, 2))


def reversing_words(p):
    if p == ID[::-1]:
        yield b""
        return
    for i in range(N - 1):
        if p[i] < p[i + 1]:
            for suffix in reversing_words(swap(p, i)):
                yield bytes([i]) + suffix


def kl_upper(perms):
    """Strict upper rows of K[u,v] = P_{u,v}(1), with implicit unit diagonal."""
    index = {p: i for i, p in enumerate(perms)}
    lengths = [length(p) for p in perms]
    bars = []
    K = [[0] * len(perms) for _ in perms]

    for j, w in enumerate(perms):
        # Q_w = q^length(w) bar(T_w), indexed by (basis index, q degree).
        if w == ID:
            Q = {(j, 0): 1}
        else:
            s = next(i for i in range(N - 1) if w[i] > w[i + 1])
            Q = defaultdict(int)
            # Multiply Q_{ws} on the right by q T_s^{-1} = T_s + 1 - q.
            for (x, k), a in bars[index[swap(w, s)]].items():
                p = perms[x]
                xs = index[swap(p, s)]
                if p[s] < p[s + 1]:
                    Q[xs, k] += a
                    Q[x, k] += a
                    Q[x, k + 1] -= a
                else:
                    Q[xs, k + 1] += a
            Q = {key: a for key, a in Q.items() if a}
        bars.append(Q)

        B = {(j, 0): 1}
        image = Counter(Q)
        for x in range(j - 1, -1, -1):
            d = lengths[j] - lengths[x]
            # At T_x the unknown polynomial contributes q^d P(q^-1)
            # to the image, so its coefficients below d/2 are already forced.
            for k in range((d + 1) // 2):
                a = image[x, k]
                if a:
                    B[x, k] = a
                    for (y, m), b in bars[x].items():
                        image[y, d - k + m] += a * b

        if {key: a for key, a in image.items() if a} != B:
            raise ArithmeticError("The reconstructed KL element fails its bar identity.")
        for (x, k), a in B.items():
            K[x][j] += a

    return [tuple((j, a) for j, a in enumerate(row) if j > i and a)
            for i, row in enumerate(K)]


@lru_cache(maxsize=None)
def moves(state, letter, exponent):
    src, dst = EDGES[letter]
    eligible = [i for i, position in enumerate(state) if position == src]
    out = []
    for chosen in combinations(eligible, exponent):
        new = list(state)
        for i in chosen:
            new[i] = dst
        out.append(tuple(new))
    return tuple(out)


def immanant_coefficients(chart, exponents, perms, upper):
    # One labelled path starts in each row. At each factor exactly exponent
    # paths must use its matrix unit; the others use the identity.
    paths = {ID: 1}
    for letter, exponent in zip(chart, exponents):
        if exponent:
            nxt = defaultdict(int)
            for state, count in paths.items():
                for new in moves(state, letter, exponent):
                    nxt[new] += count
            paths = nxt
            if not paths:
                break

    # Endpoints u give [t^exponents] M_u; solve M = K Imm backwards.
    c = [paths.get(u, 0) for u in perms]
    for i in range(len(c) - 1, -1, -1):
        c[i] -= sum(a * c[j] for j, a in upper[i])
    return c


def closure_size(seeds):
    # For these off-diagonal units E_ab and E_cd, they commute exactly
    # when both products vanish. Same-side distinct commuting swaps are
    # distant swaps; opposite-side swaps preserve both projected words.
    commutes = [[b != c and d != a for c, d in EDGES] for a, b in EDGES]
    certificates = dict(seeds)
    todo = deque(seeds)
    while todo:
        word = todo.popleft()
        exp = certificates[word]
        for i in range(CHART_LEN - 1):
            if commutes[word[i]][word[i + 1]]:
                new = swap(word, i)
                if new not in certificates:
                    # The matrix product is identical with the two variables
                    # exchanged, so the transported coefficient row is exact.
                    certificates[new] = swap(exp, i)
                    todo.append(new)
    return len(certificates)


def unpack(text):
    if not isinstance(text, str):
        raise InvalidWitness("The records field must be a Base64 string.")
    try:
        packed = base64.b64decode(text, validate=True)
    except ValueError as exc:
        raise InvalidWitness("The records field is not valid Base64.") from exc
    decoder = zlib.decompressobj()
    try:
        raw = decoder.decompress(packed)
    except zlib.error as exc:
        raise InvalidWitness("The records field is not valid zlib data.") from exc
    if not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise InvalidWitness("The records field must contain exactly one complete zlib stream.")
    return raw


def check(data):
    if not isinstance(data, dict) or type(data.get("n")) is not int or data["n"] != N:
        raise InvalidWitness("This record layout requires n equal to four.")
    others = data.get("also_refuted", [])
    if not isinstance(others, list):
        raise InvalidWitness("The additional targets must form a list.")
    targets = [data.get("w")] + others
    for p in targets:
        # In S4 the only four-entry subsequence is the whole permutation.
        if (not isinstance(p, list) or any(type(x) is not int for x in p)
                or tuple(p) not in ((3, 4, 1, 2), (4, 2, 3, 1))):
            raise InvalidWitness("A target is not a singular permutation of four entries.")

    raw = unpack(data.get("records"))
    stride = CHART_LEN * (1 + len(targets))
    if len(raw) % stride:
        raise InvalidWitness("The decompressed data ends in a partial record.")

    words = set(reversing_words(ID))
    # Each chart uniquely determines both words and its set of lower positions.
    total = len(words) ** 2 * comb(CHART_LEN, H)
    perms = sorted(permutations(ID), key=length)
    upper = kl_upper(perms)
    indices = [perms.index(tuple(x - 1 for x in p)) for p in targets]
    seeds = [{} for _ in targets]

    for offset in range(0, len(raw), stride):
        chart = raw[offset:offset + CHART_LEN]
        lower = bytes(x for x in chart if x < N - 1)
        upper_word = bytes(x - (N - 1) for x in chart if x >= N - 1)
        if lower not in words or upper_word not in words:
            raise InvalidWitness(f"Record {offset // stride + 1} contains an inadmissible chart.")
        for t, w in enumerate(indices):
            start = offset + (1 + t) * CHART_LEN
            exp = raw[start:start + CHART_LEN]
            c = immanant_coefficients(chart, exp, perms, upper)
            # This makes sum_v a_v c_v strictly negative for every allowed a.
            if c[w] > 0 and all(x <= 0 for i, x in enumerate(c) if i != w):
                seeds[t][chart] = exp

    covered = [closure_size(s) for s in seeds]
    names = ["".join(map(str, p)) for p in targets]
    winners = [name for name, count in zip(names, covered) if count == total]
    tally = ", ".join(f"{name}: {count}/{total}" for name, count in zip(names, covered))
    if winners:
        return True, (f"No required F exists for {' or '.join(winners)}: for each such target "
                      f"every chart forces a negative monomial coefficient ({tally}).")
    return False, f"The verified monomials do not obstruct every chart for any target ({tally})."


if __name__ == "__main__":
    try:
        try:
            witness = json.load(sys.stdin)
        except ValueError as exc:
            raise InvalidWitness("Standard input must contain the witness as JSON.") from exc
        refutes, reason = check(witness)
    except InvalidWitness as exc:
        refutes, reason = False, str(exc)
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
