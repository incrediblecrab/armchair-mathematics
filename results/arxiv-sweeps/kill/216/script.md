```python
"""Use the supplied theorem that H(3) is not double coset separable.

The counterexample to the outer universal is an integer k >= 4, certified
by an explicit embedding e: H(3) -> H(k). Indeed, let A, B, g be a bad
triple from the theorem. The images e(A), e(B) are finitely generated, and
injectivity keeps e(g) outside e(A)e(B). For every homomorphism q from H(k)
to a finite group, q composed with e is a homomorphism covered by the
theorem, so q(e(g)) belongs to q(e(A))q(e(B)). This uses all finite-group
homomorphisms, not just finite-level actions.
"""

import json
import time
from itertools import combinations

DEADLINE = time.monotonic() + 870  # Clock values are used only for stopping.


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def scan_step(waiting, x, pair):
    a, b = pair
    if waiting and x == a:
        return b, False
    if waiting and x == b:
        return a, False
    return x, waiting


def equals_lift(k, letters, source, target):
    """Compare two transducers on all finite words, including the empty word."""
    todo = [(True, True)]
    seen = {(True, True)}  # At most four pairs of Boolean states.
    while todo:
        check_time()
        ambient, ternary = todo.pop()
        for x in range(k):
            check_time()
            y, next_ambient = scan_step(ambient, x, target)
            if x in letters:
                z, next_ternary = scan_step(ternary, letters.index(x), source)
                lifted_output = letters[z]
            else:
                lifted_output, next_ternary = x, ternary
            if y != lifted_output:
                return False
            state = (next_ambient, next_ternary)
            if state not in seen:
                seen.add(state)
                todo.append(state)
    return True


def find_embedding(k, letters):
    images = {}
    for i, j in combinations(range(3), 2):
        check_time()
        target = (letters[i], letters[j])
        if not equals_lift(k, letters, (i, j), target):
            return None
        images[f"{i}{j}"] = target
    return {"k": k, "H3_letter_images": letters, "H3_generator_images": images}


def verify_from_definition(w):
    """Independent first-occurrence proof; does not use either transducer."""
    k = w["k"]
    letters = w["H3_letter_images"]
    images = w["H3_generator_images"]
    if type(k) is not int or k < 4 or len(letters) != 3:
        return False
    if any(type(x) is not int or not 0 <= x < k for x in letters):
        return False
    decode = {x: i for i, x in enumerate(letters)}
    if len(decode) != 3 or set(images) != {"01", "02", "12"}:
        return False

    # Write any word with a hit as u x v, where u is hit-free and x is
    # the first hit. The hit-predicate check proves that erasing unused
    # letters preserves a hit-free prefix (also an entire no-hit word).
    # The partner check proves the two replacements at x agree. Both
    # definitions leave u and v unchanged, whatever their lengths.
    for key in ("01", "02", "12"):
        check_time()
        i, j = map(int, key)
        a, b = images[key]
        if type(a) is not int or type(b) is not int or not 0 <= a < b < k:
            return False
        for x in range(k):
            check_time()
            t = decode.get(x)  # None denotes an erased letter.
            hit = x == a or x == b
            if hit != (t == i or t == j):
                return False
            if hit:
                partner = b if x == a else a
                if decode.get(partner) != (j if t == i else i):
                    return False

    # Thus on each fixed pattern of erased letters and positions the
    # advertised generators act exactly on the remaining ternary word.
    # Composition on each pattern preserves every H(3) relation. The
    # pattern with no erasures realizes every ternary word, so restriction
    # detects every nonrelation as well. This proves an embedding.
    return True


def main():
    k = 4  # Smallest in-domain rank; no in-domain rank was reported checked.
    finished = 0
    status, witness = "none_found", None
    note = "No embedding of the tested form was certified."
    try:
        for letters in combinations(range(k), 3):
            check_time()
            candidate = find_embedding(k, letters)
            finished += 1
            if candidate is None:
                continue
            if not verify_from_definition(candidate):
                status = "error"
                note = "The independent first-occurrence verification rejected the candidate."
                break
            status, witness = "counterexample", candidate
            note = "The verified embedding carries the stated H(3) nonseparability obstruction into H(4) by restriction of every finite-group homomorphism."
            break
    except TimeoutError:
        note = "The time limit was reached before a counterexample was certified."

    return {
        "status": status,
        "checked": (
            f"k=4 only; completed the generator-lift test for the first {finished} "
            "of 4 increasing three-letter supports in lexicographic order on "
            "{0,1,2,3}, without a word-depth cutoff"
        ),
        "witness": witness,
        "note": note,
    }


if __name__ == "__main__":
    print(json.dumps(main()))
```
