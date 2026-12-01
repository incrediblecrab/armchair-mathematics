```python
"""
Usage: python3 search.py P12 GRID12 [P14 GRID14]

P is the deposited polynomial's full integer bitmask (bit j is the
coefficient of x^j; decimal, 0x..., and 0b... are accepted). GRID is a
quoted JSON array of the paper's actual integer window lengths for that k.
The question supplies neither input; a rounded peak location does not
identify either one. Do not substitute an arbitrary primitive polynomial.

Each completed profile is printed as JSON before the final status line.
Divide each score numerator by score_denominator to obtain Delta, and
divide each folded length by M to obtain f.

Strict interpretation: Question 4 is a comparison, not a universal
location claim. "counterexample" refers ONLY to the stated kill test:
the deposited k=12 grid has a short maximizing length, but no short
length maximizes the exhaustive profile. A tie is not a refutation.
The k=14 profile is a comparison, not a second refutation criterion.
"""

import sys
import time

DEADLINE = time.monotonic() + 865
sys.dont_write_bytecode = True

import json


class BudgetExpired(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise BudgetExpired


def inputs():
    if len(sys.argv) not in (3, 5):
        raise ValueError(
            "Supply the deposited P12 and JSON length array GRID12, "
            "optionally followed by P14 and GRID14"
        )
    jobs = []
    for k, pos in ((12, 1), (14, 3)):
        if pos >= len(sys.argv):
            break
        m = (1 << k) - 1
        pmask, grid_text = sys.argv[pos:pos + 2]
        if len(pmask) > 64 or len(grid_text) > 262144:
            raise ValueError("Input exceeds the size bound for these profiles")
        p = int(pmask, 0)
        if p <= 0 or p.bit_length() != k + 1 or not (p & 1):
            raise ValueError(f"P{k} must be monic of degree {k} with constant term one")
        raw = json.loads(grid_text)
        if type(raw) is not list or not 1 <= len(raw) <= m:
            raise ValueError(f"GRID{k} must be a nonempty array of at most {m} lengths")
        grid = set()
        for r in raw:
            tick()
            if type(r) is not int or not 1 <= r <= m:
                raise ValueError(f"Every GRID{k} length must be an integer in [1,{m}]")
            grid.add(r)
        jobs.append((k, p, grid))
    return jobs


def centered_prefixes(np, k, p, m):
    g = np.empty(m, dtype=np.uint8)
    x = 1
    for t in range(m):
        tick()
        if x == 0 or (t != 0 and x == 1):
            raise ValueError(f"P{k} is not primitive")
        g[t] = x.bit_length() - 1
        x <<= 1
        if x & (1 << k):
            x ^= p
    if x != 1:
        raise ValueError(f"P{k} does not give the required period")
    # Order M visits every nonzero residue; they are all powers of a unit.
    # In particular, exactly 2^j residues have degree j.
    pref = np.empty((k, 2 * m), dtype=np.int64)
    for j, row in enumerate(pref):
        tick()
        steps = (g == j).astype(np.int64)
        steps *= m
        steps -= 1 << j
        row[0] = 0
        np.cumsum(steps, out=row[1:m + 1])
        if row[m] != 0:
            raise ArithmeticError("Degree frequencies disagree with the full-period counts")
        row[m:] = row[:m]
    return pref


def record(peak, score, r):
    if score > peak["numerator"]:
        peak["numerator"] = score
        peak["lengths"] = [r]
    elif score == peak["numerator"]:
        peak["lengths"].append(r)


def exhaustive(np, k, p, grid, state):
    m = (1 << k) - 1
    pref = centered_prefixes(np, k, p, m)
    peaks = {
        name: {"numerator": -1, "lengths": []}
        for name in ("grid", "short", "bulk", "full")
    }
    # Stream one length at a time, never an M-by-M table. Even the largest
    # prefix buffer is under 4 MiB. The absolute-value sum is <= 2*M*M.
    total = np.empty(m, dtype=np.int64)
    work = np.empty_like(total)
    for q in range(m // 2 + 1):
        tick()
        if q:
            total.fill(0)
            for row in pref:
                tick()
                np.subtract(row[q:q + m], row[:m], out=work)
                np.abs(work, out=work)
                total += work
            score = int(total.max()) - int(total.min())
            # At start t+q the complementary window negates each centered
            # count at start t; the shift permutes the entire set of starts.
            lengths = (q, m - q)
        else:
            score = 0
            lengths = (m,)  # Full cycle, not an inadmissible length-zero window.
        regime = "short" if 4 * q < m else "bulk"
        for r in lengths:
            record(peaks[regime], score, r)
            record(peaks["full"], score, r)
            if r in grid:  # Do not reflect a length into the sampled grid.
                record(peaks["grid"], score, r)
        state["q"] = q

    for peak in peaks.values():
        tick()
        peak["lengths"].sort()
        folded = set()
        for r in peak["lengths"]:
            tick()
            folded.add(min(r, m - r))
        peak["folded_lengths"] = sorted(folded)
    return peaks


def verify_k12(np, p, grid, peaks, state):
    # Independent orientation and arithmetic: reduce each monomial by long
    # division, then fix a start and count all literal window prefixes.
    # No centered prefix table, complement symmetry, or primary peak tracker.
    k, m = 12, 4095
    state["verification_rows"] = 0
    degrees = np.empty(2 * m, dtype=np.uint8)
    for t in range(m + 1):
        tick()
        rem = 1 << t
        while rem.bit_length() > k:
            tick()
            rem ^= p << (rem.bit_length() - k - 1)
        if rem == 0 or (rem == 1) != (t == 0 or t == m):
            raise ArithmeticError("Independent polynomial order check failed")
        if t < m:
            degrees[t] = rem.bit_length() - 1
    degrees[m:] = degrees[:m]

    lengths = np.arange(1, m + 1, dtype=np.int64)
    lo = np.full(m, 2 * m * m + 1, dtype=np.int64)
    hi = np.zeros(m, dtype=np.int64)
    sums = np.empty_like(lo)
    counts = np.empty_like(lo)
    for t in range(m):
        tick()
        window = degrees[t:t + m]
        sums.fill(0)
        for j in range(k):
            tick()
            np.cumsum(window == j, dtype=np.int64, out=counts)
            counts *= m
            counts -= lengths * (1 << j)
            np.abs(counts, out=counts)
            sums += counts
        np.minimum(lo, sums, out=lo)
        np.maximum(hi, sums, out=hi)
        state["verification_rows"] = t + 1

    spans = hi - lo
    short = 4 * np.minimum(lengths, m - lengths) < m
    sampled = np.array(sorted(grid), dtype=np.int64)
    for name, domain in (
        ("full", lengths), ("short", lengths[short]),
        ("bulk", lengths[~short]), ("grid", sampled),
    ):
        tick()
        scores = spans[domain - 1]
        top = int(scores.max())
        attaining = domain[scores == top].tolist()
        if top != peaks[name]["numerator"] or attaining != peaks[name]["lengths"]:
            raise ArithmeticError(f"Independent {name} score or attaining set disagrees")
    grid_winners = sampled[spans[sampled - 1] == spans[sampled - 1].max()]
    if not short[grid_winners - 1].any() or spans[short].max() >= spans[~short].max():
        raise ArithmeticError("Independent calculation does not refute short-peak persistence")


def coverage(states):
    parts = []
    for s in states:  # At most two entries, including on timeout.
        m = (1 << s["k"]) - 1
        q = s["q"]
        if q < 0:
            detail = "no completed lengths"
        else:
            detail = f"r={m} by full-period counts"
            if q:
                detail += (
                    f", all t=0..{m - 1} at r=1..{q}"
                    f" and hence r={m - q}..{m - 1} by complementation"
                )
        if "verification_rows" in s:
            detail += (
                f", {s['verification_rows']} independent start rows completed"
                f" in order from t=0 at every r=1..{m}"
            )
        parts.append(f"k={s['k']}, p={hex(s['p'])}: {detail}")
    return "; ".join(parts) or "No profile checked"


def main():
    states = []
    witness = None
    status = "none_found"
    note = "The exhaustive k=12 profile retains a short maximizing length."
    try:
        jobs = inputs()
        import numpy as np

        for k, p, grid in jobs:
            tick()
            s = {"k": k, "p": p, "q": -1}
            states.append(s)
            m = (1 << k) - 1
            peaks = exhaustive(np, k, p, grid, s)
            a, b = peaks["short"]["numerator"], peaks["bulk"]["numerator"]
            result = {
                "k": k, "p_mask": hex(p), "M": m, "score_denominator": 2 * m,
                "maxima": peaks,
                "winning_regime": "short" if a > b else "bulk" if b > a else "both",
            }
            if k == 12:
                # The reported three-decimal value is a consistency check,
                # not an exact fraction, a provenance test, or a tie breaker.
                for q in peaks["grid"]["folded_lengths"]:
                    tick()
                    if 4 * q < m and 2 * abs(1000 * q - 200 * m) <= m:
                        break
                else:
                    raise ValueError(
                        "The supplied k=12 data do not reproduce a grid maximizer "
                        "with folded location rounding to 0.200"
                    )
                if b > a:
                    verify_k12(np, p, grid, peaks, s)
                    witness = {
                        "refuted": "Persistence of the deposited k=12 short-grid regime",
                        "sampled_lengths": sorted(grid), **result,
                    }
                    status = "counterexample"
                    note = "Only persistence of the specific k=12 short-grid regime is refuted."
            print(json.dumps(result, separators=(",", ":")), flush=True)

    except BudgetExpired:
        if witness is not None:
            note = "The k=12 refutation was verified before the comparison time budget expired."
        elif states and "verification_rows" in states[-1]:
            status = "error"
            note = "Independent verification timed out, so no refutation is reported."
        else:
            note = "The time budget expired without a verified refutation."
    except (ValueError, ArithmeticError, ImportError, MemoryError, RecursionError) as exc:
        reason = str(exc).rstrip(".") or type(exc).__name__
        if witness is None:
            status = "error"
            note = reason + "."
        else:
            note = "The k=12 refutation was verified but the comparison stopped: " + reason + "."

    print(json.dumps({
        "status": status, "checked": coverage(states), "witness": witness, "note": note,
    }, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
```
