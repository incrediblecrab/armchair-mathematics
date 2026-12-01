```python
import time

START = time.monotonic()
SEARCH_END = START + 840
VERIFY_END = START + 880

import json


# Only the two stated families are eligible, not other k in the same residue
# classes. Start both parameter streams immediately beyond the reported checks.
MAX_K = 65_535
WINDOW = 16
SLICE = 1  # Seconds per unfinished case per sweep, in increasing k order.


class Deadline(Exception):
    pass


def check_time(end):
    if time.monotonic() >= end:
        raise Deadline


class Case:
    def __init__(self, k, parameters):
        self.k = k
        self.parameters = parameters
        self.bits = 2 * k
        self.mask = (1 << self.bits) - 1
        self.ones = self.mask // 3  # Low bit of every base-4 digit.

        # A full k-term state is a base-4 integer, oldest digit first.
        # Leading zeros are implicit; the initial block ends in its only 1.
        self.state = self.anchor = 1
        self.blocks = self.anchor_block = self.replayed = 0
        self.power = 1

        # A sufficient positive shortcut, not an assumption that all cycles
        # look like this. Verify the proposed 0122 orbit by four actual steps.
        copies = (k + 3) // 4
        tile = ((1 << (8 * copies)) - 1) // 255
        first = state = (0x1A * tile) & self.mask
        phases = []
        for _ in range(4):
            phases.append(state)
            oldest = state >> (self.bits - 2)
            digit = ((state & 3) + oldest * oldest) % 3
            state = ((state << 2) & self.mask) | digit
        if state != first or phases[2] == first:
            raise ArithmeticError("period-four shortcut failed its orbit check")
        self.four = tuple(phases)

    def search_slice(self, end):
        while time.monotonic() < end:
            s = self.state
            # Advance exactly k terms. The squared old digits modulo 3 are
            # their nonzero indicators. The new digits are their prefix sums
            # modulo 3, seeded with the last old digit.
            increments = (s | (s >> 1)) & self.ones
            q, last = divmod(((s & 3) << self.bits) | increments, 3)

            # In base-4 long division, with incoming remainder r and digit
            # d in {0,1}, the next remainder is (r+d)%3. The quotient digit
            # (4*r+d)//3 equals r except that (r,d)=(2,1) gives 3.
            # Decode those 3s to 2s, drop the seed, and append the last remainder.
            prior = q & ~((q >> 1) & self.ones)
            self.state = ((prior << 2) & self.mask) | last
            self.blocks += 1

            if self.state in self.four:
                return "four"
            if self.state == self.anchor:
                return "repeat"

            # Brent checkpoints on the k-step map, using whole states, not
            # hashes. A repeat gives a return time in terms, not necessarily
            # the least period in terms.
            if self.blocks - self.anchor_block == self.power:
                self.anchor = self.state
                self.anchor_block = self.blocks
                self.power *= 2
        return "pause"


# Independent replay uses one byte per term and the actual square modulo 3.
SQUARE = bytes((i * i) % 3 for i in range(256))
MOD3 = bytes(i % 3 for i in range(256))
ASCII_DIGITS = bytes.maketrans(b"\x00\x01\x02", b"012")
CHUNK = 128
CHUNK_MASK = (1 << (8 * CHUNK)) - 1
REPUNIT = CHUNK_MASK // 255


def replay_block(old):
    inc = old.translate(SQUARE)
    carry = old[-1]
    out = bytearray()
    for i in range(0, len(old), CHUNK):
        check_time(VERIFY_END)
        part = inc[i:i + CHUNK]
        # Multiplication by 1+256+256^2+... forms inclusive prefix sums in
        # little-endian byte lanes. Each sum is at most CHUNK+2, so no carry
        # crosses lanes. Reduce the actual sums modulo 3 at the end.
        a = int.from_bytes(part, "little") + carry
        sums = ((a * REPUNIT) & CHUNK_MASK).to_bytes(CHUNK, "little")
        digits = sums[:len(part)].translate(MOD3)
        out.extend(digits)
        carry = digits[-1]

    new = bytes(out)
    # Also substitute every replayed term directly into the recurrence.
    # Each lane adds a predecessor (<=2) and a squared residue (<=1).
    pred = old[-1:] + new[:-1]
    rhs = int.from_bytes(pred, "little") + int.from_bytes(inc, "little")
    if rhs.to_bytes(len(old), "little").translate(MOD3) != new:
        raise ArithmeticError("independent replay violated the recurrence")
    return new


def verify_return(case):
    k, a, b = case.k, case.anchor_block, case.blocks
    old = bytes(k - 1) + b"\x01"
    entry = old if a == 0 else None
    least = None

    for i in range(1, b + 1):
        check_time(VERIFY_END)
        new = replay_block(old)
        if i == a:
            entry = new
        elif i > a and least is None:
            # Search all term alignments, not just block boundaries. Starting
            # at byte 1 examines shifts 1 through k relative to the old block.
            pos = (old + new).find(entry, 1)
            if pos != -1:
                least = (i - 1 - a) * k + pos
        old = new
        case.replayed = i

    check_time(VERIFY_END)
    if entry is None or old != entry or least is None:
        raise ArithmeticError("independent replay did not confirm the return")
    digits = entry.translate(ASCII_DIGITS)
    if int(digits, 4) != case.anchor:
        raise ArithmeticError("independent replay disagreed on the cycle state")

    # The verified return puts entry on a cycle. Its first positive full-state
    # return is exactly the least eventual term period, even if a is not the
    # earliest possible cycle entry.
    return least, digits.decode("ascii")


def main():
    m, j = 12, 3
    live, good = [], []
    witness = verifying = None
    status = "none_found"
    note = "Every case in the scheduled range was certified to have least period four."

    try:
        while witness is None:
            check_time(SEARCH_END)
            while len(live) < WINDOW:
                check_time(SEARCH_END)
                km, kj = 4 * m * m + 3, 3 ** (2 * j + 1)
                k = min(km, kj)
                if k > MAX_K:
                    break
                parameters = {}
                if k == km:
                    parameters["m"] = m
                    m += 1
                if k == kj:
                    parameters["j"] = j
                    j += 1
                live.append(Case(k, parameters))

            if not live:
                break
            for case in tuple(live):
                check_time(SEARCH_END)
                result = case.search_slice(min(SEARCH_END, time.monotonic() + SLICE))
                if result == "pause":
                    continue
                if result == "repeat":
                    verifying = case.k
                    least, digits = verify_return(case)
                    if least != 4:
                        witness = {
                            "k": case.k,
                            "family_parameters": case.parameters,
                            "cycle_block_first_index_1_based": 1 + case.anchor_block * case.k,
                            "cycle_block_oldest_first": digits,
                            "verified_return_in_terms":
                                (case.blocks - case.anchor_block) * case.k,
                            "least_eventual_period": least,
                        }
                        live.remove(case)
                        status = "counterexample"
                        note = "Independent replay confirmed the cycle and its first positive full-state return."
                        break
                    verifying = None
                good.append(case.k)
                live.remove(case)

    except Deadline:
        if verifying is None:
            note = "The search budget expired without a verified counterexample; unfinished cases carry no period claim."
        else:
            note = f"The independent replay for k={verifying} timed out, so its candidate return is not reported as a refutation."
    except Exception as exc:
        status, witness = "error", None
        note = f"The computation failed with {type(exc).__name__}: {exc}."

    # At most WINDOW open entries and fewer than 130 completed k values.
    opened = [[c.k, c.blocks, c.replayed] for c in live]
    checked = (
        "Least period 4 certified for k=" + json.dumps(sorted(good))
        + "; unfinished [k, completed k-term advances from the initial block,"
        + " independently replayed k-term advances]=" + json.dumps(opened)
    )
    if witness is not None:
        checked += f"; least period {witness['least_eventual_period']} certified for k={witness['k']}"
    return {"status": status, "checked": checked, "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
