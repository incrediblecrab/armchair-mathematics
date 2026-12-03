```python
from math import factorial, isqrt, prod

def J_of(m):
    return 1 + isqrt(4*m - 1)

def hook_dimension(rows):
    s, h = sum(rows), len(rows)
    numerator = factorial(s) * prod(rows[i]-rows[j]+j-i
                                    for j in range(h) for i in range(j))
    denominator = prod(factorial(b+h-1-i) for i, b in enumerate(rows))
    f, rem = divmod(numerator, denominator)
    assert rem == 0
    return f

def partitions(s, cap):
    if s == 0:
        yield ()
    for k in range(min(s, cap), 0, -1):
        for tail in partitions(s-k, k):
            yield (k,) + tail

# Transposition lets us use the number of rows as the exact LIS column.
A = {}
balanced_checks = 0
for s in range(1, 33):
    for p in partitions(s, s):
        key = s, len(p)
        A[key] = A.get(key, 0) + hook_dimension(p)**2
    assert sum(A[s,h] for h in range(1,s+1)) == factorial(s)
    for h in range(1, s+1):
        q, r = divmod(s, h)
        f = hook_dimension((q+1,)*r + (q,)*(h-r))
        assert A[s,h] >= f*f
        assert f*f * (s+h)**((h-1)*(h+2)) >= h**(2*s)
        balanced_checks += 1
print("exact balanced-shape checks:", balanced_checks)

# Unnormalized split A(v,i) A(w,j) (L(w,j)-L(v,i)).
def split(v, w, i, j):
    return (A[v,i]*(A[w+1,j]-A.get((w,j-1),0))
            - A[w,j]*(A[v+1,i]-A.get((v,i-1),0)))

checked = with_loss = dominated = 0
for w in range(8, 32):
    for m in range(2, w//4+1):
        v, J = m-1, J_of(m)
        for d in range(3, v+w+1):
            terms = {j: split(v,w,d-j,j)
                     for j in range(max(1,d-v), min(w,d-1)+1)}
            full = sum(A.get((v,d-j),0)*A.get((w+1,j),0)
                       - A.get((v+1,d-j),0)*A.get((w,j),0)
                       for j in range(1,d))
            assert full == sum(terms.values())
            if d > v+J:
                assert min(terms.values()) > 0
                continue
            h = min(d-1, J)
            assert terms[h] >= A[w,h]
            assert all(j < h for j,t in terms.items() if t < 0)
            loss = -sum(min(0,t) for t in terms.values())
            assert loss <= 2*v*factorial(v)*(h-1)**(2*w)
            checked += 1
            with_loss += loss > 0
            dominated += terms[h] > loss
print("d<=v+J: checked, with negative splits, designated gain beats loss:",
      checked, with_loss, dominated)

# Exact cutoffs for the proposed sufficient inequality, not for the conjecture.
print("m J first_w_ge_4m")
for m in (2,3,4,5,8,16,32,64,107,128):
    v, J = m-1, J_of(m)
    E, K = (J-1)*(J+2), 2*v*factorial(v)
    def wins(w):
        return J**(2*w) > K*(J-1)**(2*w)*(w+J)**E
    lo = hi = 4*m
    assert not wins(lo)
    while not wins(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if wins(mid):
            hi = mid
        else:
            lo = mid
    assert not wins(hi-1) and wins(hi)
    # This ratio of successive margins stays >1 thereafter.
    assert J**2*(hi+J)**E > (J-1)**2*(hi+J+1)**E
    print(m, J, hi)
```
