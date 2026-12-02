```python
# Removing the degree-4 hub in any lift leaves branches of orders
# 1, 2, 2A, 2B, independent of the kink. For a type with minimum
# part >= 3, every non-hub block lies in one of the two long branches.
def branch_test(A, B, parts):
    n = sum(parts)
    assert n == 4 + 2*A + 2*B and min(parts) >= 3
    for h in sorted(set(parts)):
        rest = list(parts)
        rest.remove(h)  # reserve the hub block
        sums = 1        # bit s means some subset of rest sums to s
        for x in rest:
            sums |= sums << x
        lo, hi = max(0, n - h - 2*B), 2*A
        if lo <= hi and (sums >> lo) & ((1 << (hi - lo + 1)) - 1):
            return True
    return False

for q in (11, 13, 17, 19):
    n = 2*q
    row = []
    for A in range(1, (q-2)//2 + 1):
        B = q-2-A
        for k in range(2, n//3 + 1):
            m, r = divmod(n, k)
            t = (m,)*(k-r) + (m+1,)*r
            if not branch_test(A, B, t):
                row.append(k)
                break
        else:
            row.append(None)
    print("q =", q, "obstructing block counts k by increasing A:", row,
          "lifts excluded independently of kink:", (q-4)*sum(k is not None for k in row))
```
