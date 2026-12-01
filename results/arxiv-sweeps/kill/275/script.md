```python
import json
import time
from itertools import permutations

DEADLINE = time.monotonic() + 870  # Leave time to unwind and print the result.


class DeadlineReached(Exception):
    pass


def check_time():
    if time.monotonic() >= DEADLINE:
        raise DeadlineReached


def count_tableaux(k):
    # Bit v-1 records that symbol v already occurs in this column.
    columns = [0] * k

    def fill(width, col, unused):
        if col == width:
            if width == k:
                return 1
            return fill(width + 1, 0, (1 << (width + 1)) - 1)

        choices = unused & ~columns[col]
        total = 0
        while choices:
            check_time()
            bit = choices & -choices
            choices ^= bit
            columns[col] |= bit
            total += fill(width, col + 1, unused ^ bit)
            columns[col] ^= bit
        return total

    # Strict reading: the two length-3 rows occupy distinct positions.
    # Count ordered pairs; do not identify row, column, or symbol symmetries.
    total = 0
    for bottom in permutations((1, 2, 3)):
        check_time()
        for above in permutations((1, 2, 3)):
            check_time()
            if any(a == b for a, b in zip(bottom, above)):
                continue
            for col, (a, b) in enumerate(zip(bottom, above)):
                columns[col] = (1 << (a - 1)) | (1 << (b - 1))
            total += fill(4, 0, (1 << 4) - 1)
    return total


def independent_count(shape):
    # Use an explicit left-aligned grid. Place each symbol in an empty cell
    # of its row, checking the actual cells below it rather than using masks.
    grid = [[0] * width for width in shape]

    def place(row, symbol):
        if row < 0:
            return 1
        if symbol > shape[row]:
            return place(row - 1, 1)

        total = 0
        for col in range(shape[row]):
            check_time()
            if grid[row][col] != 0:
                continue
            for lower in range(row + 1, len(shape)):
                check_time()
                if col < shape[lower] and grid[lower][col] == symbol:
                    break
            else:
                grid[row][col] = symbol
                total += place(row, symbol + 1)
                grid[row][col] = 0
        return total

    return place(len(shape) - 1, 1)


def search():
    completed = []

    def result(status, note, witness=None):
        checked = "; ".join(f"k={k}: LT={n}" for k, n in completed)
        return {
            "status": status,
            "checked": checked or "No k fully checked",
            "witness": witness,
            "note": note,
        }

    verifying = False
    try:
        # Revisit shorter prefixes rather than storing a frontier of fillings.
        for k in range(5, 11):
            check_time()
            actual = count_tableaux(k)
            predicted = 9 * 4 ** (k - 3)
            if actual == predicted:
                completed.append((k, actual))
                continue

            verifying = True
            shape = list(range(k, 3, -1)) + [3, 3]
            recount = independent_count(shape)
            if recount != actual:
                return result(
                    "error",
                    f"At k={k} the search counted {actual} but the verifier counted {recount}.",
                )

            completed.append((k, actual))
            return result(
                "counterexample",
                "Independent enumeration of the explicit grid confirmed the mismatch.",
                {"k": k, "lambda": shape, "LT": recount, "predicted_LT": predicted},
            )
    except DeadlineReached:
        if verifying:
            return result("error", f"Time expired before the mismatch at k={k} could be verified.")
        return result("none_found", f"Time expired before enumeration at k={k} was complete.")

    return result("none_found", "Every count for k=5 through k=10 matched the conjecture.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
