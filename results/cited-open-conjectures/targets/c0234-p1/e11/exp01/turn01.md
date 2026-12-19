```python
from fractions import Fraction
from math import comb, gcd, prod
from functools import reduce
from sympy import factorint

def replay(word, add, sub, mul, k=34):
    assert len(word) == 38 and all(word)
    L, R = [0]*(k+1), [0]*(k+1)
    seen = [set(), set()]
    for t, w in enumerate(word):
        side = t % 2
        moving, fixed = (L, R) if side == 0 else (R, L)
        moving[0] = add(moving[0], w)
        for i in range(2, k+1):
            rhs = mul(R[0], L[i-2]) if i % 4 >= 2 else mul(L[0], R[i-2])
            moving[i] = sub(rhs, fixed[i])
            if i == 2 and side == 0:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all(add(L[i], R[i]) == (mul(R[0], L[i-2]) if i % 4 >= 2
                    else mul(L[0], R[i-2])) for i in range(2, k+1))
        seen[side].add(tuple(moving))
    return not any(L) and not any(R), *(len(s) for s in seen)

def repeated(b, p=0):
    norm = (lambda x: x % p) if p else Fraction
    div = (lambda x,y: x * pow(y,-1,p) % p) if p else (lambda x,y: Fraction(x,y))
    b = norm(b)
    if any(norm(b+i) == 0 for i in (0,1,2)):
        return None
    h = norm(b+1)
    # F = 1 + b(1+z)^10 c - h(1+z)c^2, z=Y-1.
    c = [norm(1)]
    def f(j):
        return norm(int(j == 0) + b*sum(x*comb(10,j-i) for i,x in enumerate(c) if 0 <= j-i <= 10)
                    - h*sum(x*y for i,x in enumerate(c) for s,y in enumerate(c) if j-i-s in (0,1)))
    for j in range(1,9):
        c.append(div(f(j), norm(b+2)))
    assert all(f(j) == 0 for j in range(9))
    cy = [norm(sum(c[j]*comb(j,i)*(-1)**(j-i) for j in range(i,9))) for i in range(9)]
    A = [norm(comb(9,i)*(-1)**i) for i in range(10)]
    P = [norm(-h*x) for x in cy] + [b]
    rev = []
    for j in range(19,0,-1):
        dst, src = (P,A) if j % 2 else (A,[0]+P)
        if len(src) != len(dst) or not src[-1] or not dst[-1]:
            return None
        w = div(dst[-1],src[-1])
        rev.append(w)
        dst[:] = [norm(x-w*y) for x,y in zip(dst,src)]
        assert dst.pop() == 0
    assert A == [1] and P == []
    half = rev[::-1]
    return half + [div(w,h) if i % 2 == 0 else norm(w*h) for i,w in enumerate(half)]

def ordinary_ops(p):
    norm = (lambda x: x % p) if p else (lambda x: x)
    return (lambda x,y: norm(x+y), lambda x,y: norm(x-y), lambda x,y: norm(x*y))

products = []
for b in (-3,1,2,3):
    word = repeated(b)
    if word is None:
        print("Q", b, "illegal peel")
        continue
    cert = replay(word, *ordinary_ops(0))
    print("Q", b, "closed, distinct L/R:", cert, "first/last half letters:", str(word[0]), str(word[18]))
    assert cert == (True,19,19)
    products.append(prod(abs(w.numerator)*w.denominator for w in word))
assert products
G = reduce(gcd, products)
bad = factorint(G)
print("product gcd factorization:", bad)

# Bits encode polynomials in a over F_2, without a modulus.
def pmul(x,y):
    v = 0
    while y:
        if y & 1:
            v ^= x
        x <<= 1
        y >>= 1
    return v
xor = int.__xor__
two = replay(([2,2,2,3]+[1]*15)*2, xor, xor, pmul)
print("F2[a] closed, distinct L/R:", two)
assert two == (True,19,19)

for prime in sorted(bad):
    p = int(prime)
    if p == 2:
        continue
    for b in range(1,min(p-2,1025)):
        word = repeated(b,p)
        if word:
            cert = replay(word,*ordinary_ops(p))
            print("Fp",p,"b",b,"h",(b+1)%p,"half",word[:19],"replay",cert)
            assert cert == (True,19,19)
            break
    else:
        print("needs another construction:",p,"admissible b tested:",min(p-3,1024))
```
