```python
from itertools import accumulate
from math import comb

def triple(k, t, s, M):
    d = k*t
    lam = tuple(M*t*max(k-i, 0) for i in range(5))
    mu = tuple(M*d-x for x in reversed(lam))
    nu = tuple(M*x for x in (d+s, d, d, d, d-s))
    return lam, mu, nu

def lr(lam, mu, nu):
    # Fill nu/mu with content lam. A weakly increasing row is determined
    # by its multiplicities; its reading word visits letters in reverse order.
    weight = tuple(x for x in lam if x)
    q = len(weight)
    assert sum(weight) == sum(nu)-sum(mu)

    def visit(r, used, prev):
        w = nu[r]-mu[r]
        remaining = tuple(a-b for a, b in zip(weight, used))
        caps = tuple(min(a, used[j-1]-used[j]) if j else a
                     for j, a in enumerate(remaining))
        # Cells <= j below must end no farther right than cells < j above,
        # including the inner partition's offset in each row.
        upper = (tuple(mu[r-1]-mu[r]+v for v in accumulate(prev, initial=0))[:q]
                 if r else (w,)*q)
        if r == 4:
            return int(sum(remaining) == w
                       and all(a <= b for a, b in zip(remaining, caps))
                       and all(a <= b for a, b in zip(accumulate(remaining), upper)))
        tail = [0]*(q+1)
        for j in reversed(range(q)):
            tail[j] = tail[j+1]+caps[j]
        row = [0]*q

        def fill(j, left):
            if j == q:
                return visit(r+1, tuple(a+b for a, b in zip(used, row)), tuple(row))
            lo = max(0, left-tail[j+1])
            hi = min(left, caps[j], upper[j]-(w-left))
            total = 0
            for row[j] in range(lo, hi+1):
                total += fill(j+1, left-row[j])
            return total

        return fill(0, w)

    return visit(0, (0,)*q, (0,)*q)

def box_coefficient(k, cap, degree):
    # Inclusion-exclusion for [z^degree](1-z^(cap+1))^k/(1-z)^k.
    return sum((-1)**j * comb(k, j) * comb(degree-j*(cap+1)+k-1, k-1)
               for j in range(min(k, degree//(cap+1))+1))

cases = {(k,t,s,M) for k in (2,3,4) for t in (2,3)
         for s in range(k*t+1) for M in (1,2,3)}
controls = ((2,2), (3,1), (4,1))
cases.update((k,2,s,M) for k,s in controls for M in range(1,7))
counts = {}
for k,t,s,M in sorted(cases):
    value = lr(*triple(k,t,s,M))
    expected = box_coefficient(k,t*M,s*M)
    assert value == expected, ((k,t,s,M), value, expected)
    counts[k,t,s,M] = value

print("Direct LR counts agreeing with box formula:", len(counts))
for k in (2,3,4):
    for t in (2,3):
        print("k,t =", (k,t), "C(1) in order s=0,...,kt:",
              [counts[k,t,s,1] for s in range(k*t+1)])
for k,s in controls:
    print("triple =", triple(k,2,s,1), "C(1)..C(6) =",
          [counts[k,2,s,M] for M in range(1,7)])
```
