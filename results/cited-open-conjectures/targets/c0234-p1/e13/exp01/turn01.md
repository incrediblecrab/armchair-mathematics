```python
import sympy as sp
from sympy.polys.rings import ring

X, d, h, z, t = sp.symbols("X d h z t")
I = sp.eye(2)
K = sp.diag(1, -1)
J = sp.Matrix([[0, 1], [1, 0]])
Q = sp.Matrix([[X, 0], [1, -1]])
def U(a, x): return sp.Matrix([[1, a*x], [0, 1]])
def V(a, x): return sp.Matrix([[1, 0], [a*x, 1]])
def same(A, B): return (A-B).applyfunc(sp.expand) == sp.zeros(2)

assert same(K*U(1,X)*V(d,X)*K, U(-1,X)*V(-d,X))
assert same(U(1,X)*V(d,X)*K*Q, Q*U(d,X**2)*J)
assert same(J*U(d,z)*J, V(d,z))
# Store W_w(z) as [[a(z²), z*b(z²)], [z*c(z²), e(z²)]].
# Encode a product by [[a(t), b(t)], [t*c(t), e(t)]].
# At t=h*z² the same encoding recovers W_d(z), where even letters gain h.
H = sp.diag(z,1)
assert same(H*sp.Matrix([[1,d],[0,1]]), U(d,z)*H)
assert same(H*sp.Matrix([[1,0],[d*t,1]]).subs(t,h*z**2), V(h*d,z)*H)
print("Universal sign, basis-change, flip, and odd/even scaling identities: passed over Z.")

def replay(word, k, p):
    L, R = [0]*(k+1), [0]*(k+1)
    left, right = [tuple(L)], [tuple(R)]
    for j, a in enumerate(word):
        assert a % p
        new, fixed, history = (L,R,left) if j%2 == 0 else (R,L,right)
        new[0] = (new[0]+a) % p
        for i in range(2,k+1):
            rhs = R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2]
            new[i] = (rhs-fixed[i]) % p
            if j%2 == 0 and i == 2:
                L[1] = L[2]
        history.append(tuple(new))
    assert left[-1] == left[0] and right[-1] == right[0]
    n = len(word)//2
    for i in range(n):
        for l in (left[i], left[(i+1)%n]):
            r = right[i]
            assert l[1] == l[2] and r[1] == 0
            assert all((l[j]+r[j]-(r[0]*l[j-2] if j%4 in (2,3) else l[0]*r[j-2]))%p == 0
                       for j in range(2,k+1))
        assert left[i] != left[(i+1)%n] and right[i] != right[(i+1)%n]
    counts = len(set(left[:-1])), len(set(right[:-1]))
    assert counts == (n,n)
    return counts

def rhos(word, p):
    prev, cur = [0], [1]
    for a in word:
        nxt = [(a*(cur[i] if i<len(cur) else 0) +
                (prev[i-1] if 1<=i<=len(prev) else 0)) % p
               for i in range(max(len(cur),len(prev)+1))]
        prev, cur = cur, nxt
    return cur

def test(w, h, p):
    m = len(w)
    S, x = ring("X", sp.GF(p))
    def W(word):
        A,B,C,D = S.one,S.zero,S.zero,S.one
        for j,a in enumerate(word):
            if j%2 == 0:
                B,D = B+a*x*A,D+a*x*C
            else:
                A,C = A+a*x*B,C+a*x*D
        return A,B,C,D
    A,B,C,D = W(w)
    b = int(B[(m,)]) % p
    assert b and B+h*C == b*x**m
    v = []
    for j,a in enumerate(w):
        s = (-1)**j
        v.extend((s%p, (s*a*(h if j%2 else 1))%p))
    word = v + [(-a)%p for a in v]
    A,B,C,D = W(v)
    c = pow(h,m//2,p)*b % p
    f = c*x**(2*m)
    assert c and A-D == f
    assert W(word) == (1+f*A,-f*B,f*C,1-f*D)
    outer, inner = rhos(v,p), rhos(v[1:-1],p)
    assert outer[1:m] == inner[:m-1]
    print(f"F_{p}, m={m}, h={h}, b={b}, tr(W_v K)={c}*X^{2*m}")
    if m == 11:
        print("v =", tuple(v))
        print("Thm 2 (21), both sides for i=1,...,10:", outer[1:m])
    for k in (4*m-5,4*m-4):
        print(f"  Eq (1), k={k}: closed zero edge; distinct left/right =", replay(word,k,p))

test((1,2,3,6,2,2,5,1,3,2,5), 5, 7)
test((3,4,1,3,1,2,1,4,2,3,4,4,4,1,4,2,4,2,1), 2, 5)
test((5,1,6,3,3,5,6,1,6,3,2,2,3,6,3,2,2,1,3), 1, 7)
```
