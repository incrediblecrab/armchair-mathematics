```python
# Rank both roots independently, including for the path and the shortest comets.
B = 1 << 104
B2 = B * B

def ranked_brackets(n, k):
    ell = n - 2*k
    # In the normalized leaf-sum basis the nonzero spectrum is that of a
    # Jacobi path. Its squared edge weights are k,1,...,1,k for k>0.
    weights = ([k] + [1]*(ell-1) + [k]) if k else [1]*(ell-1)
    scaled = [w*B2 for w in weights]

    def above(s):
        # Leading minors of sI-BJ; omit zeros for the strict-above count.
        a, b = 1, s
        sign, changes = 1, 0  # s >= 0
        for c in scaled:
            a, b = b, s*b - c*a
            if b:
                new = 1 if b > 0 else -1
                changes += new != sign
                sign = new
        return changes

    def isolate(j):
        lo, hi = 0, 9*B  # rho^2 <= n-1 <= 65
        assert above(lo) >= j and above(hi) < j
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= j:
                lo = mid
            else:
                hi = mid
        return lo  # lo < B*lambda_j <= lo+1

    b1, b2 = isolate(1), isolate(2)
    assert b1 > b2+1
    return b1-b2-1, k, b2

print("B =", B)
print("n  comets  winning_k  b2  L  U_numerator=L+3  runner_k  min_other_L")
for n in range(61, 67):
    rows = sorted(ranked_brackets(n, k) for k in range((n-2)//2+1))
    L, k, b2 = rows[0]
    otherL, otherk, _ = rows[1]
    assert L+3 < otherL
    print(n, len(rows), k, b2, L, L+3, otherk, otherL, flush=True)
```
