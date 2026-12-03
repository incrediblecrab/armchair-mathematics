```python
from math import comb
from random import Random
from collections import Counter
import sympy as S
from sympy.polys.fields import field

def peel(A, P, sub, mul, div):
    back = []
    for j in range(20, 0, -1):
        assert (len(A),len(P)) == (j//2+1,(j+1)//2)
        if not A[-1] or not P[-1]:
            return None
        if j & 1:
            t = div(P[-1], A[-1])
            P = [sub(x,mul(t,y)) for x,y in zip(P[:-1],A)]
        else:
            t = div(A[-1], P[-1])
            A = [A[0]]+[sub(x,mul(t,y)) for x,y in zip(A[1:-1],P)]
        back.append(t)
    assert A == [1] and not P
    return back[::-1]

def replay(w, zero, add, sub, mul, neg):
    assert len(w) == 20 and all(w)
    L,R = [zero]*37,[zero]*37
    seen = [[set(),set()] for _ in (35,36)]
    for j,t in enumerate(w+[neg(x) for x in w]):
        s = j%2
        V,U = (R,L) if s else (L,R)
        for z,k in enumerate((35,36)):
            seen[z][s].add(tuple(V[:k+1]))
        V[0] = add(V[0],t)
        for i in range(2,37):
            rhs = mul(R[0],L[i-2]) if i%4 >= 2 else mul(L[0],R[i-2])
            V[i] = sub(rhs,U[i])
            if i == 2 and not s:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == zero
        assert all(add(L[i],R[i]) == (mul(R[0],L[i-2]) if i%4 >= 2 else mul(L[0],R[i-2]))
                   for i in range(2,37))
    counts = [tuple(map(len,row)) for row in seen]
    assert not any(L+R) and counts == [(20,20),(20,20)]
    return counts

p = 7
Y = S.Symbol("Y")
one = S.Poly(1,Y,modulus=p)
yp = S.Poly(Y,Y,modulus=p)
add = lambda x,y: (x+y)%p
sub = lambda x,y: (x-y)%p
mul = lambda x,y: (x*y)%p
div = lambda x,y: x*pow(y,-1,p)%p
neg = lambda x: (-x)%p

def divisors9(fs,i=0,h=one):
    if h.degree() == 9:
        yield h
        return
    if i == len(fs):
        return
    f,m = fs[i]
    for j in range(m+1):
        if h.degree() > 9:
            break
        yield from divisors9(fs,i+1,h)
        h = h*f

rng = Random(40)
count = Counter()
for trial in range(1,3001):
    D = [1]+[rng.randrange(p) for _ in range(8)]+[rng.randrange(1,p)]
    a = rng.randrange(1,p)
    A = D+[a]
    dp = S.Poly.from_list(D[::-1],Y,modulus=p)
    ap = dp + a*yp**10
    f = (ap*dp-one).exquo(yp)
    unit,fs = f.factor_list()
    for bp in divisors9(fs):
        count["tested monic degree-nine divisors"] += 1
        b = [int(x)%p for x in bp.all_coeffs()[::-1]]
        w = peel(A,b,sub,mul,div)
        if w is None:
            continue
        print("F7 trial",trial,dict(count),"D ascending",D,"a",a,"b ascending",b,
              "half",w,"replay",replay(w,0,add,sub,mul,neg),flush=True)
        break
    else:
        continue
    break
else:
    print("F7 search budget ended",dict(count),flush=True)

# Test whether one symbolic certificate over F3(d) covers every extension.
from operator import add, sub, mul, truediv, neg
K,d = field("d",S.GF(3))
o,z = K.one,K.zero
def c(i):
    return K(i%3)
s = d*d
e = [o]
for j in range(1,9):
    quad = sum((e[i]*e[j-i] for i in range(1,j)),z)
    lin = sum((c(comb(10,j-i))*e[i] for i in range(j)),z)
    e.append(-(s*quad+(o-s)*lin)/(o+s))
E = [sum((c((-1)**(j-i)*comb(j,i))*e[j] for j in range(i,9)),z) for i in range(9)]
b = [c((-1)**i*comb(9,i)) for i in range(10)]
D = [d*x+(o-d*E[0])*y for x,y in zip(E+[z],b)]
w = peel(D+[(o-s)/d],b,sub,mul,truediv)
assert w is not None
fac = set()
for x in w:
    for poly in (x.numer,x.denom):
        for f,m in poly.factor_list()[1]:
            fac.add(str(f.monic().as_expr()))
print("F3(d) distinct monic letter factors",sorted(fac),flush=True)
print("F3(d) negative-tail symbolic replay",replay(w,z,add,sub,mul,neg),flush=True)
```
