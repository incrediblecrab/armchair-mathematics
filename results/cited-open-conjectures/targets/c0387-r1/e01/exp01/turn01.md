```python
from math import comb

def sweep(D, g, w, ell, top_limit=384, full_limit=54):
    def degree(a, b, c):
        W = w[0]*a + w[1]*b + w[2]*c
        if W % D or (ell[0]*a + ell[1]*b + ell[2]*c) % g:
            return None
        return a+b+c-W//D

    digits = [[(wi*j, li*j % g) for j in range(D//wi)]
              for wi, li in zip(w, ell)]
    rank = D*g
    unit = (1,) + (0,)*(rank-1)
    transitions = []
    for ds in digits:
        transitions.append([
            tuple((((z-e) % D)*g + (u-v) % g, 1 if z >= e else -1)
                  for e, v in ds)
            for z in range(D) for u in range(g)
        ])

    def step(p, block):
        return tuple(sum(p[i] if sign == 1 else -p[i] for i, sign in row)
                     for row in transitions[block])

    dual = []
    p = unit
    for c in range(top_limit+1):
        dual.append(tuple((1 if z == 0 else -1)*p[(-z % D)*g + (-u % g)]
                          for z in range(D) for u in range(g)))
        p = step(p, 2)

    signed_small = {}
    top_cases = top_zero = top_neg = 0
    least_top = first_top_neg = first_top_zero = None
    pa = unit
    for a in range(1, top_limit-1):
        pa = step(pa, 0)
        pab = pa
        for b in range(1, top_limit-a):
            pab = step(pab, 1)
            for c in range(1, top_limit-a-b+1):
                s = degree(a,b,c)
                if s is None or s % 2:
                    continue
                value = sum(x*y for x,y in zip(pab, dual[c]))
                if (s//2) % 2:
                    value = -value
                key = (a+b+c, a, b, c, s, value)
                top_cases += 1
                if value < 0:
                    top_neg += 1
                    first_top_neg = min(first_top_neg or key, key)
                elif value == 0:
                    top_zero += 1
                    first_top_zero = min(first_top_zero or key, key)
                else:
                    item = (value, a+b+c, a, b, c)
                    least_top = min(least_top or item, item)
                if a+b+c <= full_limit:
                    signed_small[a,b,c] = value

    print("D,g", D,g, "n <=",top_limit, "even-degree cases",top_cases,
          "negative",top_neg,"zero",top_zero,"least positive",least_top,
          "first negative",first_top_neg,"first zero",first_top_zero, flush=True)

    # Pack the z-coefficients into integer limbs. Every coefficient is
    # at most the total number of digit choices, <= D**full_limit.
    bits = (D**full_limit).bit_length()
    mask = (1 << bits)-1
    def packed_step(p, block):
        return tuple(sum(p[(u-v) % g] << (bits*e) for e,v in digits[block])
                     for u in range(g))

    cases = neg = zero = entries = checked_top = 0
    first_neg = first_zero = least_positive = None
    pa = (1,) + (0,)*(g-1)
    for a in range(1, full_limit-1):
        pa = packed_step(pa, 0)
        pab = pa
        for b in range(1, full_limit-a):
            pab = packed_step(pab, 1)
            p = pab
            for c in range(1, full_limit-a-b+1):
                p = packed_step(p, 2)
                s = degree(a,b,c)
                if s is None:
                    continue
                h = [(p[0] >> (bits*D*j)) & mask for j in range(s+1)]
                assert h[0] == h[-1] == 1 and h == h[::-1]
                assert sum(h)*rank == (D//w[0])**a*(D//w[1])**b*(D//w[2])**c
                gamma = []
                for j in range(s//2+1):
                    gamma.append(h[j]-sum(comb(s-2*i,j-i)*x
                                          for i,x in enumerate(gamma)))
                if s % 2 == 0:
                    assert gamma[-1] == signed_small[a,b,c]
                    checked_top += 1
                cases += 1
                entries += len(gamma)-1
                for j, x in enumerate(gamma[1:], 1):
                    key = (a+b+c,a,b,c,j,x)
                    if x < 0:
                        neg += 1
                        first_neg = min(first_neg or key, key)
                    elif x == 0:
                        zero += 1
                        first_zero = min(first_zero or key, key)
                    else:
                        item = (x,a+b+c,a,b,c,j)
                        least_positive = min(least_positive or item, item)
                if (a,b,c) in {(2,2,2),(1,1,1),(4,4,4),(1,3,3),(1,1,5)}:
                    print("sample", (a,b,c), "s", s, "h",h,"gamma",gamma)
    assert checked_top == len(signed_small)
    print("full n <=",full_limit,"ordered cases",cases,"nonconstant entries",entries,
          "negative entries",neg,"zero entries",zero,"least positive",least_positive,
          "first negative",first_neg,"first zero",first_zero, flush=True)

sweep(6,3,(1,1,1),(0,1,2))
sweep(4,2,(1,1,2),(1,0,1))
```
