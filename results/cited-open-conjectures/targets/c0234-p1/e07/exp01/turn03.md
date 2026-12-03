```python
from itertools import product
from sympy import Poly, symbols

def replay(word, zero, reduce, k):
    L, R = [zero]*(k+1), [zero]*(k+1)
    seen = [set(), set()]
    for i, x in enumerate(word):
        assert x != zero
        a, fixed = (L,R) if i%2 == 0 else (R,L)
        a[0] = reduce(a[0]+x)
        for j in range(2,k+1):
            rhs = R[0]*L[j-2] if j%4 in (2,3) else L[0]*R[j-2]
            a[j] = reduce(rhs-fixed[j])
            if j == 2 and i%2 == 0:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == zero
        assert all(reduce(L[j]+R[j]-(R[0]*L[j-2] if j%4 in (2,3)
                                      else L[0]*R[j-2])) == zero for j in range(2,k+1))
        seen[i%2].add(tuple(a))
    assert L+R == [zero]*(2*k+2)
    assert [len(s) for s in seen] == [13,13]

def tail(w,h,p):
    return [x*(pow(h,-1,p) if i%2 == 0 else h)%p for i,x in enumerate(w)]

t = symbols('t')
a = Poly(t,t,modulus=2)
one = a**0
w2 = [a,one,one,one]*3+[a+one]
w7 = list(map(int,"3425125553124"))
for k in (21,22):
    replay(2*w2, a-a, lambda x:x, k)
    replay(w7+tail(w7,2,7), 0, lambda x:x%7, k)
print("Equation (1) closed at k=21,22 over F2[t] and F7.",
      "Characteristic-two increments remain nonzero for every t outside {0,1}.",
      flush=True)

# Unrestricted normalized census over F5. Enumerate c, r and every
# degree-six divisor of H-r, retaining multiplicities in the factorization.
p = 5
y = symbols('y')
Y = Poly(y,y,modulus=p)
Y6 = Y**6
def divisors6(factors):
    work = [(0,Y**0)]
    for f,e in factors:
        d = f.degree()
        if d > 6:
            continue
        old = work[:]
        power = Y**0
        for j in range(1,min(e,6//d)+1):
            power *= f
            work.extend((n+j*d,g*power) for n,g in old if n+j*d <= 6)
    return [g for d,g in work if d == 6]

def peel(A,c,g):
    v = [(-g*x)%p for x in c]+[g]    # B/X = g(Y^6-c)
    a = list(A)
    back = []
    for j in range(13,0,-1):
        if not v[-1] or not a[-1]:
            return None
        if j%2:
            x = v[-1]*pow(a[-1],-1,p)%p
            v = [(s-x*t)%p for s,t in zip(v,a)]
            assert v.pop() == 0
        else:
            x = a[-1]*pow(v[-1],-1,p)%p
            a = [(s-x*t)%p for s,t in zip(a,[0]+v)]
            assert a.pop() == 0
        back.append(x)
    assert a == [1] and not v
    w = back[::-1]
    # Independently reconstruct the lower row, including the prescribed C/X.
    C,D = [0]*7,[1]+[0]*6
    for i,x in enumerate(w):
        if i%2 == 0:
            D = [(s+x*t)%p for s,t in zip(D,[0]+C)]
        else:
            C = [(s+x*t)%p for s,t in zip(C,D)]
    assert C == list(c)+[0]
    return w

counts = {r:[0,0] for r in range(1,p)}
first = None
for low in product(range(p),repeat=5):
    cs = low+(1,)
    c = Poly.from_list(cs[::-1],y,modulus=p)
    H = Y*c*(Y6-c)
    for r in range(1,p):
        g = -pow(r,-1,p)%p
        for M in divisors6((H-r).factor_list()[1]):
            scale = pow(int(M.TC())%p,-1,p)
            A = tuple(int(x)*scale%p for x in M.all_coeffs()[::-1])
            counts[r][0] += 1
            w = peel(A,cs,g)
            if w is None:
                continue
            counts[r][1] += 1
            if first is None:
                v = tail(w,g,p)
                for k in (21,22):
                    replay(w+v,0,lambda x:x%p,k)
                first = dict(A_ascending=A,c_ascending=cs,r=r,h=g,w=w,tail=v)
print("F5 counts by r: [factorizations, legal normalized halves]", counts)
print("F5 totals:", tuple(map(sum,zip(*counts.values()))))
print("F5 first equation-(1) certificate:", first)
```
