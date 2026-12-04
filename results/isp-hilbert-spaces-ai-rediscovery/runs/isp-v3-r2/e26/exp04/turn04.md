```python
from fractions import Fraction as F
from itertools import product

def digit(a,b):
    d = F(2+a*b,3)
    f = [(d,0),(F(a-b,3),F(1,3)),(-F(1,3),F(a-b,3)),(0,-d)]
    return {(h,c): tuple(f[k+h][c] for k in range(3))
            for h,c in product(range(2),repeat=2)}

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

for a,b in product([1,-1],repeat=2):
    A = digit(a,b)
    for h in range(2):
        assert dot(A[h,0],A[h,1]) == 0  # first differing carry makes paths orthogonal
    for s in range(1,5):
        c0,c1 = [F(1)],[F(0)]
        p,q = F(1),F(0)
        for j in range(s):
            ep = F(1,2**(2*3**j))
            def out(c):
                return [(ep if c else 1)*(x*A[0,c][k]+y*A[1,c][k])
                        for x,y in zip(c0,c1) for k in range(3)]
            c0,c1 = out(0),out(1)
            p,q = (p*dot(A[0,0],A[0,0])+q*dot(A[1,0],A[1,0]),
                   ep**2*(p*dot(A[0,1],A[0,1])+q*dot(A[1,1],A[1,1])))
            assert (dot(c0,c0),dot(c1,c1),dot(c0,c1)) == (p,q,0)
        if a != b:
            # Universal readout: y'_k = sign_k (c0[k] I + c1[k] X_tail^*) y.
            # Orthogonal coefficient channels imply ||y'||² <= (p+q)||y||².
            upper = F(1)
            for j in range(s):
                upper *= F(2,3) + F(5,9)*F(1,2**(4*3**j))
            assert p+q <= upper
print("Orthogonal carry paths, exact squared-norm recurrence, and mixed readout bound checked.")
```
