```python
from math import perm
from fractions import Fraction

def ratio(m, i, j):
    d = j - i
    return Fraction((2*j + 1) * perm(m-i, d),
                    (2*i + 1) * perm(m+j+1, d))

def certificate(m, a, b, c, rab, rbc):
    # Alternating moments of (k-m)^j divided by the positive integer w_b.
    out = []
    for j in range(5):
        val = 0
        for s, w in ((a, 1/rab), (b, Fraction(1)), (c, rbc)):
            val += ((-1)**((m+s) % 2) * (1 + (-1)**j) * w
                    * Fraction((m+s+1)*s**j - (m-s)*(s+1)**j, 2*s+1))
        out.append(val)
    assert out[:4] == [0]*4 and out[4] != 0
    return list(map(str, out))

def search(label, first_gaps, second_gaps):
    enumerated = impossible = above_at_start = bracketed = equal1 = equal2 = 0
    largest_crossing = 0
    first_hits = []
    for v in second_gaps:
        for u in first_gaps:
            # R(a,b) < (2b+1)/(2a+1). Writing x=a+1/2, y=b+1/2,
            # this requires x(x+y) < v(2y+v), impossible if a >= 2v.
            for a in range(1, 2*v):
                enumerated += 1
                b, c = a+u, a+u+v
                ha, hb, hc = a*(a+1), b*(b+1), c*(c+1)
                if (2*b+1)*(hc-hb) <= (2*a+1)*(hc-ha):
                    impossible += 1
                    continue
                A = (2*c+1)*(hc-ha)
                B = (2*b+1)*(hb-ha)
                def cmp(m):
                    return A*perm(m-b, v) - B*perm(m+c+1, v)

                lo = max(4097, c+1)
                z = cmp(lo)
                if z > 0:
                    above_at_start += 1
                    continue
                if z == 0:
                    hi = lo
                else:
                    hi = 2*lo
                    while cmp(hi) < 0:
                        lo, hi = hi, 2*hi
                    while hi-lo > 1:
                        mid = (hi+lo)//2
                        if cmp(mid) < 0:
                            lo = mid
                        else:
                            hi = mid
                    z = cmp(hi)
                bracketed += 1
                largest_crossing = max(largest_crossing, hi)
                if z:
                    continue
                equal1 += 1
                m = hi
                rbc, rab = ratio(m, b, c), ratio(m, a, b)
                assert rbc == Fraction(hb-ha, hc-ha)
                needed = Fraction(hc-ha, hc-hb)
                if len(first_hits) < 5:
                    first_hits.append((m,a,b,c,str(rbc),str(rab),str(needed)))
                if rab == needed:
                    equal2 += 1
                    print("COUNTEREXAMPLE (m,a,b,c), R(b,c), R(a,b), centered moments / w_b:",
                          (m,a,b,c), rbc, rab, certificate(m,a,b,c,rab,rbc), flush=True)
    assert enumerated == impossible + above_at_start + bracketed
    print(label, dict(enumerated=enumerated, excluded_by_Rab_ceiling=impossible,
                      Rbc_already_above_at_first_m=above_at_start,
                      crossings=bracketed, largest_crossing_m=largest_crossing,
                      exact_Rbc=equal1, both_exact=equal2), flush=True)
    if first_hits:
        print("First equalities (m,a,b,c,Rbc,Rab,required_Rab):", first_hits, flush=True)

# For each listed gap pair this covers ALL translations a and ALL 2m > 8192.
search("both odd gaps 3..95", range(3,96,2), range(3,96,2))
search("first odd gap 97..4095; second odd gap 3..15",
       range(97,4096,2), range(3,16,2))
```
