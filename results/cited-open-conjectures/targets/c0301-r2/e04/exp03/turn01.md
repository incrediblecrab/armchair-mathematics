```python
from math import isqrt
import numpy as np

targets = [(t, (353**t - 1) // 16) for t in (1, 2)]
N = targets[-1][1]
states = [(a, b) for a in range(3) for b in range(3 - a)]
transitions = []
for a, b in states:
    choices = []
    for dest, (i, j) in enumerate(states):
        for u in range(3 - max(a, i) - max(b, j)):
            h = u + i + j
            if h:
                choices.append((dest, h, u))
    transitions.append(choices)

# At most two parts in each pair of sizes (2j-1,2j), so weight >= ceil(length^2/2).
base = np.zeros((len(states), N + 1), dtype=object)
base[:, 0] = 1
history = [base]
array = base[0].copy()
for length in range(1, isqrt(2 * N) + 1):
    d = 2 * length
    cur = np.zeros_like(base)
    for state, choices in enumerate(transitions):
        for dest, h, u in choices:
            if h <= length:
                shift = d - u
                cur[state, shift:] += history[h - 1][dest, :N + 1 - shift]
    # The omitted h=0 choice contributes q^d times the (0,0) state.
    free = cur[0]
    for m in range(d, N + 1):
        free[m] += free[m - d]
    cur[1:, d:] += free[:N + 1 - d]
    array += free
    history = [cur, history[0]]

def multiply_euler(series, step):
    result = series.copy()
    j = 1
    while step * j * (3*j - 1) // 2 <= N:
        for delta in (-1, 1):
            shift = step * (j * (3*j + delta) // 2)
            if shift <= N:
                if j % 2:
                    result[shift:] -= series[:N + 1 - shift]
                else:
                    result[shift:] += series[:N + 1 - shift]
        j += 1
    return result

signed_array = multiply_euler(multiply_euler(array, 1), 2)
signed_product = [0] * (N + 1)
reps = {m: [] for _, m in targets}
for r in range(-isqrt(N) - 1, isqrt(N) + 2):
    e = 4*r*r - r
    if e > N:
        continue
    bound = isqrt((N - e) // 4)
    for s in range(-bound, bound + 1):
        m = e + 4*s*s
        signed_product[m] += 1 - 2*((r + s) & 1)
        if m in reps:
            reps[m].append((r, s))

# Independently expand the original product: the two theta residues are 3 and 4 mod 8.
product = [1] + [0] * N
for d in range(1, N + 1):
    residue = d % 8
    denominator = 1 + int(d % 2 == 0)
    numerator = 2*int(residue == 0) + int(residue in (3, 5)) + 2*int(residue == 4)
    assert denominator >= numerator
    for _ in range(denominator - numerator):
        for m in range(d, N + 1):
            product[m] += product[m - d]

first_raw = next((m for m in range(N + 1) if array[m] != product[m]), None)
first_signed = next((m for m in range(N + 1) if signed_array[m] != signed_product[m]), None)
print("boundary=(0,2,0), degrees checked:", N + 1)
print("first original mismatch:", first_raw, "first normalized mismatch:", first_signed)
if first_raw is not None:
    print("first mismatch (degree, array, product):", first_raw, array[first_raw], product[first_raw])
for t, m in targets:
    print("t, N:", t, m, "representations:", reps[m])
    print("normalized (array, product, predicted):", signed_array[m], signed_product[m], (-1)**t * (t + 1))
    print("original (array, product):", array[m], product[m])
```
