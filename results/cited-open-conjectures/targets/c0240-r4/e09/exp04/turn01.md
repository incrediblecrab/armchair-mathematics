```python
from collections import Counter

n = 23
B = (0, 1, 6, 7, 13, 14)
full = (1 << n) - 1
T = [sum(1 << ((b + t) % n) for b in B) for t in range(n)]
U = sum(1 << x for start in (0, 6, 13) for x in range(start, start + 4))

def witnesses(s):
    return sum(1 << t for t, block in enumerate(T) if s & block == block)

assert witnesses(U) == 0b111
hist = Counter()
parts = [Counter() for _ in range(3)]
for t in range(3):
    free = full ^ T[t]
    extra = free
    while True:
        s = T[t] | extra
        if not any(s & T[j] == T[j] for j in range(t)):
            w = witnesses(s)
            k = w.bit_count()
            hist[k] += 1
            if k >= 3:
                parts[t][w] += 1
        if extra == 0:
            break
        extra = (extra - 1) & free

raw = sum(hist.values())
assert raw == 3 * 2**17 - 2 * 2**14
sizes = [sum(p.values()) for p in parts]
pool = sum(sizes)
assert pool == raw - hist[1] - hist[2]
print("anchor shifts:", [t for t in range(n) if U & T[t] == T[t]])
print("distinct supersets:", raw, "by full witness count:", sorted(hist.items()))
print("eligible pool:", pool, "principal size:", 2**17, "pool minus principal:", pool - 2**17)
print("eligible sets by first anchor shift:", sizes)
if pool > 2**17:
    print("distinct eligible masks by first anchor shift:", [len(p) for p in parts])
```
