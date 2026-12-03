```python
from math import comb, prod

def enumerate_profiles(q, D, k):
    cap = q - 1
    weak, marks = cap - D, D + 4
    C = [comb(cap, i) for i in range(q)]
    W = [comb(weak, i) for i in range(weak + 1)]
    M = [comb(marks, t) for t in range(marks + 1)]
    profiles = [0] * (min(k, 3) + 1)
    indexed = [0] * len(profiles)
    unmarked_22 = 0
    shear_free_slice = 0

    for j in range(len(profiles)):
        for b0 in range(min(weak, j*q) + 1):
            for b3 in range(min(cap, j*q - b0) + 1):
                rem = j*q - b0 - b3
                for b2 in range(max(0, rem-cap), min(cap, rem) + 1):
                    b1 = rem - b2
                    v1, v2 = b1 + b2, b2 + (q//3)*(b3 % 3)
                    upper_weight = W[b0]*C[b1]*C[b2]*C[b3]
                    for t, mark_weight in enumerate(M):
                        a1, a2, a3 = (-t-v1) % q, (-t-v2) % q, (-t-b3) % q
                        a0 = (k-j)*q - t - a1 - a2 - a3
                        if 0 <= a0 <= cap:
                            profiles[j] += 1
                            indexed[j] += upper_weight*mark_weight*C[a0]*C[a1]*C[a2]*C[a3]
                            if k == 4 and j == 2 and t == 0:
                                unmarked_22 += 1
                                if b0 == 0 and b3 % 3 == 0:
                                    shear_free_slice += 1
    return profiles, indexed, unmarked_22, shear_free_slice

for q in (9, 27, 81):
    D = q - 5
    assert sum(enumerate_profiles(q, D, 1)[1]) == 0
    profiles, indexed, unmarked, sliced = enumerate_profiles(q, D, 4)
    m = q // 3
    assert sliced == (m-1)*(3*m-2)//2

    # Order: lower origin, e1, e2, e3, mark; upper origin, Ue1, Ue2, Ue3.
    x = (q-2, 3, 2, q-3, 0, 0, q-1, q-2, 3)
    caps = (q-1,)*4 + (D+4, q-1-D) + (q-1,)*3
    a0, a1, a2, a3, t, b0, b1, b2, b3 = x
    sums = (a1+t+b1+b2, a2+t+b2+m*b3, a3+t+b3, b0+b1+b2+b3)
    assert sum(caps) == 8*q-4 and all(0 <= v <= c for v,c in zip(x,caps))
    assert sum(x) == 4*q and sums == (2*q, 2*q, q, 2*q)
    weight = prod(comb(c,v) for c,v in zip(caps,x))
    assert indexed[2] >= weight == ((q-1)*comb(q-1,2)*comb(q-1,3))**2

    print(f"q={q} D={D} N_q=0 profiles_by_j={profiles} N_4q={sum(indexed)}")
    print(f"  unmarked_2+2_profiles={unmarked} shear_free_slice={sliced} witness_weight={weight}")
```
