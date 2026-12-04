```python
from math import isqrt

# Tighten the modulus coverage of the completed V=32768 conic sieve,
# without assuming any additional conic seeds have been tested.
V, J = 32768, 16

def can_escape(a, b, q, h):
    # a,b are offsets from the first positive square x^2, so x >= 1.
    # The root span is at most sqrt(1+b*q)-sqrt(1+a*q).
    # If b-a <= J, escape requires that upper bound to be >= h.
    if b-a > J:
        return True
    d = (b-a)*q - h*h
    return d >= 0 and d*d >= 4*h*h*(1+a*q)

def earliest(q, h):
    # Escape is easier when the left endpoint decreases or the right
    # endpoint increases. Thus this path is componentwise earliest.
    path = [0, 1]
    while len(path) < 13:
        a, b = path[-2], path[-1]+1
        while not can_escape(a, b, q, h):
            b += 1
        path.append(b)
    return path

def dp(q, h):
    # Independent exhaustive index DP over all 13-hit layouts in [0,56].
    states = {(0,b) for b in range(1,57)}
    for size in range(3,14):
        states = {(b,c) for a,b in states for c in range(b+1,57)
                  if can_escape(a,c,q,h)}
    return len(states)

for step, h in [(1,V+1), (2,2*(V+1))]:
    # For even q all roots have the same parity; dividing the raw
    # increments by their gcd reduces the endpoint span by at least 2.
    lo, hi = 0, 1
    while earliest(step*hi,h)[-1] > 56:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if earliest(step*mid,h)[-1] > 56:
            lo = mid
        else:
            hi = mid
    for t in (lo,hi):
        q = step*t
        path = earliest(q,h)
        states = dp(q,h)
        assert bool(states) == (path[-1] <= 56)
        print(f"q_step={step} h={h} q={q} earliest={path} final_DP_states={states}")

print("benchmark indices:", [n for n in range(57) if isqrt(1+24*n)**2 == 1+24*n])
```
