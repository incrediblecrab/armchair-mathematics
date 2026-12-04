```python
from math import comb, factorial
from collections import Counter
from itertools import product

# Reserve the most frequent triple type as single-pair fillers. After
# subtracting its pair height, each other triple type gives zero-sum
# filler blocks of h identical pairs. The translation preserves length-P sums.
for q in (8, 16, 32, 64):
    h, P, T, Btot = q//2, 7*q//2, 4*q-4, q+5
    total = direct = 0
    minR = T
    for a in range(T//4+1):
        for b in range(a, (T-a)//3+1):
            for c in range(b, (T-a-b)//2+1):
                d = T-a-b-c
                mult = 24
                for n in Counter((a,b,c,d)).values():
                    mult //= factorial(n)
                R = d + h*(a//h + b//h + c//h)
                total += mult
                minR = min(minR, R)
                assert d >= h-1  # all filler lengths from 0 through R are attainable
                if R >= P:
                    direct += mult
                else:
                    L = P-R
                    # Give every remaining triple pair weight 2, every double pair 1.
                    # At weight >= 2q-1 the F_2 group-ring product of (1+[g])
                    # vanishes: the augmentation ideal has top degree 2q-2.
                    assert 2*(T-R) + Btot - 2*(L-1) == 2*q-1
                    # A prefix reaching that weight uses at most 2q-1 pairs.
                    assert (L-1) + (2*q-1) <= P
    assert total == comb(T+3,3)
    print("q, ordered A, filler-only A, min R, certified ordered (A,B,v):",
          q, total, direct, minR, total*comb(Btot+2,2)*q**6)

# Stress the distinction between the even-only search and the full test:
# enumerate the full nine-variable system on a near-obstruction with
# A=(0,0,h-3,P-1), B=(3,3,q-1), v=((1,2),(1,3),(2,3)).
for q in (8, 16, 32, 64):
    h, P = q//2, 7*q//2
    r, a = h-3, P-1
    witnesses = []
    N = 0
    for s,t1,t2,t3 in product(range(r+1), range(4), range(4), range(q)):
        z = P-s-t1-t2-t3
        if not 0 <= z <= a:
            continue
        x = 2*z + t1+t2+2*t3
        y = 2*(s+z) + 2*t1+3*t2+3*t3
        if x%q or y%q:
            continue
        witnesses.append((0,0,s,z,t1,t2,t3,x//q,y//q))
        N += comb(r,s)*comb(a,z)*3**(s+z)*comb(3,t1)*comb(3,t2)*comb(q-1,t3)
    print("q, all feasible (s,t,c), indexed N:", q, witnesses, N)
```
