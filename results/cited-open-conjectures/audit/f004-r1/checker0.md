```python
def inversions(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i + 1:])


def is_permutation(p):
    return sorted(p) == list(range(1, len(p) + 1))


k, n = 4, 15
R = (9, 11, 13, 10, 12, 14, 8)
L = (2, 4, 6, 1, 3, 5, 7)
word = R * 3 + R[:-1] + (7, 8) + L * 3 + L[:-1]

w = list(range(1, n + 1))
counts = [0] * (n - 1)
for i in word:
    if not 1 <= i < n:
        raise ValueError(f"Invalid generator s_{i} in S_{n}")
    w[i - 1], w[i] = w[i], w[i - 1]
    counts[i - 1] += 1
w = tuple(w)

position = 9
deleted = w[position - 1]
kept = w[:position - 1] + w[position:]
rank = {x: r for r, x in enumerate(sorted(kept), start=1)}
pattern = tuple(rank[x] for x in kept)

# The minimum adjacent-swap word length of a permutation is its inversion count.
inv_w = inversions(w)
reduced = len(word) == inv_w
bounded = all(c <= k for c in counts)
inv_pattern = inversions(pattern)
capacity = k * (len(pattern) - 1)

print(f"k = {k}, n = {n}")
print(f"word = {word}")
print(f"w = {w}, permutation = {is_permutation(w)}")
print(f"word length = {len(word)}, inv(w) = {inv_w}, reduced = {reduced}")
print(f"counts for s_1 through s_{n - 1} = {counts}, all <= k = {bounded}")
print(f"deleted position = {position}, deleted value = {deleted}")
print(f"standardised w' = {pattern}, permutation = {is_permutation(pattern)}")
print(f"inv(w') = {inv_pattern}, maximum length with each generator used <= k = {capacity}")

if (isinstance(k, int) and k >= 4 and is_permutation(w) and reduced and bounded
        and deleted == 7 and is_permutation(pattern) and inv_pattern > capacity):
    print("VERDICT: REFUTES")
else:
    print("Reason: the supplied word and the inversion bound do not certify a violation.")
    print("VERDICT: UNDECIDED")
```
