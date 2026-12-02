```python
from collections import Counter, deque

# From turn 1: column j of row i is present iff bit j is set.
# Every retained transition has D=0 in every matching of that tile type.
tile = {1: (2, 12, 3, 4), 2: (12, 3, 12, 3)}
I = (1, 2, 4, 8)

def mul(A, B):
    out = []
    for row in A:
        targets = 0
        for j in range(4):
            if row & (1 << j):
                targets |= B[j]
        out.append(targets)
    return tuple(out)

def trace_mask(A):
    return sum((1 << i) & A[i] for i in range(4))

# Saturating the hub length at 3 preserves exactly the simple-cycle cutoff.
start = (I, 0, False)
rep = {start: ()}
todo = deque([start])
while todo:
    state = todo.popleft()
    A, h, has_one = state
    for k, B in tile.items():
        dest = (mul(A, B), min(3, h+k), has_one or k == 1)
        if dest not in rep:
            rep[dest] = rep[state] + (k,)
            todo.append(dest)

eligible = [s for s in rep if s[1:] == (3, True)]
print("reachable augmented states including empty:", len(rep))
print("one-link-containing simple-hub product classes:", len(eligible))
print("closed boundary-state masks and class counts:",
      sorted(Counter(trace_mask(s[0]) for s in eligible).items()))
print("representatives with empty zero-weight trace:",
      [rep[s] for s in eligible if not trace_mask(s[0])])

# Check trace(A^n) directly for each base class, including base words whose
# hub is too short until repeated. Stop only on exact recurrence.
fail = []
for state, word in rep.items():
    A, h, has_one = state
    if not has_one:
        continue
    P, length, n = A, h, 1
    seen = set()
    while (P, length) not in seen:
        seen.add((P, length))
        if length == 3 and not trace_mask(P):
            fail.append((word, n))
        P, length, n = mul(P, A), min(3, length+h), n+1
print("admissible repetition failures before exact recurrence:", fail)
```
