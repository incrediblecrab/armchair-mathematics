```python
# Test a possible interlacing proof for projective geometries: weight each
# permutation by q^inv, and separate allowed starts by first letter.
import numpy as np
for q in (0.25,1,3):
    A=B=[1+0j]; t=-1+0.1j
    for n in range(2,9):
        A,B=([q**i*(sum(A[i:])+t*sum(B[:i])) for i in range(n)],
             [q**i*sum(A[i:]) for i in range(n)])
        arg=lambda v:np.round(np.unwrap(np.angle(v))/np.angle(t),2)
        if n in (5,8):print(q,n,'phases A',arg(A),'B',arg(B[:-1]))
```

