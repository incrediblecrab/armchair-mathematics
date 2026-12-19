```python
from collections import Counter
from itertools import combinations

def parts(n, total, cap):
    if n == 0:
        if total == 0:
            yield ()
        return
    for x in range(min(cap, total-n+1), (total+n-1)//n-1, -1):
        for rest in parts(n-1, total-x, x):
            yield (x,) + rest

patterns = [m for m in parts(13, 85, 8)
            if m[0] == 8 and sum(x//3 for x in m) <= 22]
assert len(patterns) == 141

# Reuse the same 25 -> 15 lemma inside the heavy flat. After translation,
# W = 3H (under the ternary-to-triple-sum identification), and the image
# of the preimage of H in C9^5/W is elementary abelian of order 3^5.
# Reserve 4h packets, pad with 10-2h OTHER inside packets, then take
# 15 from any 25 remaining inside terms. Thus only the total number of
# outside terms and packets matters, not the positions or any lift.
for h in range(6):
    pad = 10-2*h
    assert 6*h + 3*pad + 15 == 45
    print("rank, required inside packets, required inside terms:",
          h, 4*h+pad, 12*h+3*pad+25)

def placement(m, h, outside):
    heavy = sum(x >= 6 for x in m)
    assert all(x < 6 for x in outside)
    if heavy < 2*h:
        return "too few heavy labels"
    p_out = sum(x//3 for x in outside)
    p_in = sum(x//3 for x in m)-p_out
    if p_in >= 14+2*h:
        return "old flat"
    if p_in >= 10+2*h and 85-sum(outside) >= 55+6*h:
        return "inside ternary lemma"
    if h == 4 and p_in >= 18 and p_out >= 2:
        return "mixed ternary lemma"
    return "not certified"

closed_by_rank = Counter()
closed_all = Counter()
rank4_misses = Counter()
rank4_outs = Counter()
for m in patterns:
    H, P = sum(x>=6 for x in m), sum(x//3 for x in m)
    light = m[H:]
    all_outs = {s for i in range(len(light)+1) for s in combinations(light,i)}
    all_h_ok = True
    for h in range(6):
        misses = [s for s in (all_outs if h<5 else [()])
                  if placement(m,h,s) in ("too few heavy labels","not certified")]
        if not misses:
            closed_by_rank[H,h] += 1
        else:
            all_h_ok = False
            if h == 4 and H >= 10:
                rank4_misses[H,P] += 1
                rank4_outs.update(misses)
    if all_h_ok:
        closed_all[H,P] += 1

for H in range(7,12):
    print("H, #patterns, #universally certified at each fixed heavy rank 0..5:",
          H, sum(sum(x>=6 for x in m)==H for m in patterns),
          [closed_by_rank[H,h] for h in range(6)])
print("certified for every rank and placement:", sorted(closed_all.items()),
      "total", sum(closed_all.values()))
print("residual rank-four pattern counts with H>=10:", sorted(rank4_misses.items()))
print("outside multiplicities on all such residual placements "
      "(counts are patterns per distinct outside multiset):", sorted(rank4_outs.items()))
```
