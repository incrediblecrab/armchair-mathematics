```python
from math import factorial, prod

print("m n floor(log2(B)) B>=3", flush=True)
for m in range(2, 11):  # m=1 is an endpoint: its entry only squares.
    h = m**4
    n = m * h
    f, rem = divmod(factorial(n) * prod(factorial(i) for i in range(m)),
                    prod(factorial(h + i) for i in range(m)))
    assert rem == 0
    num, den = f**4, (m*m - 1)**(2*n)
    e = num.bit_length() - den.bit_length()
    if (num << max(0, -e)) < (den << max(0, e)):
        e -= 1
    print(m, n, e, num >= 3*den, flush=True)
    if num >= 3*den:
        print("First passing rectangular certificate: floor(B) =", num // den)
        break
```
