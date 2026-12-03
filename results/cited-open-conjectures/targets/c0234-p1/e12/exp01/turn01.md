```python
from fractions import Fraction as Q
from math import comb, gcd, prod
from sympy import factorint

b = [Q((-1)**i * comb(9, i)) for i in range(10)]

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def peel(A, P, limit=False):
    A, P = A[:], P[:]
    backward = []
    for j in range(20, 1 if limit else 0, -1):
        if (len(A), len(P)) != (j//2+1, (j+1)//2):
            return None, (j, len(A)-1, len(P)-1)
        if j % 2:
            t = P[-1]/A[-1]
            P = trim([p-t*a for p, a in zip(P, A)])
        else:
            t = A[-1]/P[-1]
            A = trim([A[0]] + [a-t*p for a, p in zip(A[1:], P)])
        backward.append(t)
    return backward[::-1], (A, P)

def make(d):
    d = Q(d)
    s = d*d
    e = [Q(1)]
    for j in range(1, 9):
        r = s*sum(e[i]*e[j-i] for i in range(1, j))
        r += (1-s)*sum(comb(10, j-i)*e[i] for i in range(j))
        e.append(-r/(1+s))
    E = [sum(e[j]*comb(j,i)*(-1)**(j-i) for j in range(i,9)) for i in range(9)]
    D = [d*x+(1-d*E[0])*y for x,y in zip(E+[0],b)]
    A = D+[(1-s)/d]
    AD = [sum(A[i]*D[t-i] for i in range(len(A)) if 0 <= t-i < len(D))
          for t in range(20)]
    AD[0] -= 1
    assert D[0] == 1
    assert all(sum(comb(t,j)*AD[t] for t in range(j,20)) == 0 for j in range(9))
    return A

def replay(word, k):
    L, R = [Q(0)]*(k+1), [Q(0)]*(k+1)
    seen = [set(), set()]
    for j,t in enumerate(word):
        assert t
        side = j % 2
        V, other = (L,R) if not side else (R,L)
        seen[side].add(tuple(V))
        V[0] += t
        for i in range(2,k+1):
            rhs = R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2]
            V[i] = rhs-other[i]
            if i == 2 and not side:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all(L[i]+R[i] == (R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2])
                   for i in range(2,k+1))
    assert not any(L+R)
    return tuple(map(len,seen))

wl, terminal = peel([Q(0)]*10+[Q(1)], b, limit=True)
print("limit w2,...,w20:", None if wl is None else list(map(str,wl)))
print("limit remaining (A,P):",terminal)
g = 0
for d in range(2, 13):
    w, end = peel(make(d), b)
    if w is None:
        print("failed d,degree status:", d,end)
        continue
    assert end == ([1],[])
    full = w+[-t for t in w]
    counts = [replay(full,k) for k in (35,36)]
    assert counts == [(20,20),(20,20)]
    bad = prod(abs(t.numerator)*t.denominator for t in w)
    g = gcd(g,bad)
    small = {}
    rest = g
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        while rest%p == 0:
            rest //= p
            small[p] = small.get(p,0)+1
    print("d",d,"zero-edge replays",counts,"gcd small factors",small,
          "remaining cofactor",rest if rest.bit_length()<150 else f"{rest.bit_length()} bits")
print("final gcd factorization:",factorint(g) if rest.bit_length()<150 else "not factored")
```
