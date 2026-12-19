```python
from math import comb, prod
from sympy import symbols, expand

def witness(q, r, d):
    a = [d if i % 2 == 0 else q-d for i in range(r)]
    if d == 0 or d == q:
        return [0]*r, [q-t for t in a], a[:]
    if r == 1:
        return [q-2], [1], [1]
    if r == 3:
        return [q-d, d, 0], [q-d, d, q-d], [d, 0, 0]
    x = [q-t for t in a]
    y = x[:]
    v = [0]*r
    if r % 2:
        x[:5] = [q-d, d, q-d, 0, d]
        y[:5] = [0, d, q-d, 0, 0]
        v[:5] = [d, q-d, d, q-d, 0]
    return x, y, v

def certificate(x, y, v):
    Y = sum(y)
    return sum(x)+Y+sum(v), Y, [
        x[i]+Y-y[i]+v[i-1]+v[i] for i in range(len(x))
    ]

# Symbolic seeds. After the five-site seed, each extra pair has no
# incident selected edges and adds q to the total complementary count.
A, B = symbols("A B", integer=True, positive=True)
Q = A+B
for r in (1, 2, 3, 5, 7):
    x, y, v = witness(Q, r, A)
    L, Y, coords = certificate(x, y, v)
    multiples = [1] if r == 1 else [1,1] if r == 2 else [2,2,1] if r == 3 else (
        [(r-1)//2]*5 + [(r-3)//2]*(r-5)
    )
    assert expand(L-r*Q) == 0
    assert all(expand(c-n*Q) == 0 for c,n in zip(coords, multiples))
    print("symbolic rank", r, "x,y,v =", (x,y,v), "length/q =", r,
          "Y =", expand(Y), "coordinate multiples of q =", multiples)

tested = 0
for q in range(2, 33):
    for r in range(1, 26):
        for d in range(q+1):
            a = [d if i%2 == 0 else q-d for i in range(r)]
            x, y, v = witness(q, r, d)
            assert all(0 <= X < q and 0 <= Y <= q-t and 0 <= V <= t
                       for X,Y,V,t in zip(x,y,v,a))
            L, Y, coords = certificate(x,y,v)
            assert L == r*q and all(c % q == 0 for c in coords)
            w = prod(comb(q-1,X)*comb(q-t,Yi)*comb(t,V)
                     for X,Yi,V,t in zip(x,y,v,a))
            assert w > 0
            if 0 < d < q and r >= 2:
                assert w == (comb(q-1,d)*comb(q-1,q-d))**(r//2)
            if (q,r,d) == (4,5,1):
                print("starting case uniform witness:", x,y,v,
                      "length =", L, "coordinates =", coords, "indexed weight =", w)
            tested += 1
print("cap, length, coordinate and indexed-weight verifications:", tested)
```
