```python
from importlib.util import find_spec
from ctypes.util import find_library
from math import factorial
for s in ('flint', 'gmpy2', 'mpmath', 'numpy', 'sympy'):
    print(s, bool(find_spec(s)))
for s in ('flint', 'arb', 'gmp', 'mpfr', 'mpc'):
    print('library', s, find_library(s))
for m in (4, 5):
    n = m**6
    H = (8*m*m-1).bit_length()
    a, b = 2*m**3-2*m, 2*m**3+6*m
    print('n, H, window, input, CRT bits:', n, H, (a,b), (a-H-1,b+H+1), factorial(n).bit_length())
```
