```python
from sympy import symbols, expand, collect

# x^2 modulo 24 has period 12. Include x=0 and every possible starting square.
classes = {}
for x in range(12):
    classes.setdefault(x*x % 24, []).append(x)
print("Root classes modulo 12:", classes)

phase = tuple(x for x in range(6) if x*x % 24 == 1)
assert phase == (1, 5)
k, t = symbols("k t", integer=True, nonnegative=True)

# m = 2k+p; t counts shifts of six in the starting root.
# W is the difference of the endpoint indices, not the window length W+1.
for p in (0, 1):
    def endpoint(s):
        cycles, last = divmod(s + p - 1, 2)
        return 6*(t + k + cycles) + phase[last]

    r = endpoint(0).subs(t, 0)
    b = expand((r*r - 1)/24)
    print(f"m=2k+{p}, k>={1-p}: r_m={r}, b_m={b}")
    for s, base in enumerate(phase):
        first, last = 6*t + base, endpoint(s)
        deficit = collect(expand((last**2 - first**2)/24 - b), t)
        print(f"  start={first}: W-b_m = {deficit}")
        expected = ((3*k-1)*t, (3*k-2)*t+k-1) if p == 0 else (3*k*t, 3*k*t+2*k)
        assert expand(deficit - expected[s]) == 0

# Check whether any nonprimitive starting square escapes the phase calculation.
for a, roots in sorted(classes.items()):
    if a == 1:
        continue
    gaps = [y-x for x, y in zip(roots, roots[1:] + [roots[0]+12])]
    print(f"a mod 24={a}: cyclic root gaps={gaps}")
    assert min(gaps) >= 4
# Thus for m>=3 the root span is >=4(m-1)>=3m-1>=r_m,
# giving 24W >= span^2 >= r_m^2 > 24b_m. For m=1,2 use W>=m-1=b_m.

roots = [x for x in range(50) if x*x % 24 == 1]
indices = [(x*x-1)//24 for x in roots[:13]]
print("m=13 benchmark indices:", indices)
print("m=13 widths starting at 1 and 5:", indices[-1], (roots[13]**2-25)//24)
```
