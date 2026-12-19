```python
from itertools import product
from math import gcd
from sympy import Poly, symbols

# Cartan convention: A[i][j] = <simple root j, simple coroot i>.
systems = {
    "B2": ([[2,-2],[-1,2]], [1,2]),
    "G2": ([[2,-3],[-1,2]], [1,3]),
    "F4": ([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], [1,1,2,2])
}
for typ, (A, lengths) in systems.items():
    n = len(A)
    todo = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    roots = set(todo)
    while todo:
        v = todo.pop()
        for i in range(n):
            w = list(v)
            w[i] -= sum(a*b for a,b in zip(A[i],v))
            w = tuple(w)
            if w not in roots:
                roots.add(w)
                todo.append(w)
    def dot(v,w):
        return sum(v[i]*lengths[i]*A[i][j]*w[j] for i in range(n) for j in range(n))
    s,l = (max((v for v in roots if min(v) >= 0 and dot(v,v) == 2*d), key=sum)
           for d in (1,max(lengths)))
    dual = tuple(reversed([s[i]*lengths[i] for i in range(n)]))
    assert dual == l
    assert sum(s)+sum(l) > max(map(sum,roots))  # No positive mixed root.
    weights = (2*dot(s,l)//dot(l,l), 2*dot(l,s)//dot(s,s))
    assert weights == (1,max(lengths))
    print(typ, "root count",len(roots),"highest short/long",s,l,
          "cross Cartan integers",weights)

X = symbols("X")
def field(r,f):
    q = r**f
    digits = [tuple((a//r**i)%r for i in range(f)) for a in range(q)]
    for coeff in product(range(r),repeat=f):
        if coeff[0] and Poly(X**f+sum(c*X**i for i,c in enumerate(coeff)),
                             X,modulus=r).is_irreducible:
            break
    def enc(v):
        return sum((c%r)*r**i for i,c in enumerate(v))
    def add(a,b):
        return enc([x+y for x,y in zip(digits[a],digits[b])])
    def mul(a,b):
        v = [0]*(2*f-1)
        for i,x in enumerate(digits[a]):
            for j,y in enumerate(digits[b]):
                v[i+j] += x*y
        for k in range(2*f-2,f-1,-1):
            for i,c in enumerate(coeff):
                v[k-f+i] -= v[k]*c
        return enc(v[:f])
    def pw(a,e):
        if not a:
            assert e >= 0
            return int(e == 0)
        e %= q-1
        b = 1
        while e:
            if e & 1:
                b = mul(b,a)
            a = mul(a,a)
            e //= 2
        return b
    return coeff,add,mul,pw

for typ,r,f in [("Sz",2,3),("small Ree",3,5),("large Ree",2,7),
                ("split A1",3,5)]:
    q = r**f
    order = {"Sz":q**2*(q**2+1)*(q-1),
             "small Ree":q**3*(q**3+1)*(q-1),
             "large Ree":q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1),
             "split A1":q*(q*q-1)//gcd(2,q-1)}[typ]
    assert gcd(order,f) == 1
    E = 2 if typ == "split A1" else 2+r**((f+1)//2)
    coeff,add,mul,pw = field(r,f)
    neg = lambda a: mul(r-1,a)
    scales = {}
    for t in range(1,q):
        scales.setdefault(pw(t,E),t)
    fixed_reps = {mul(s,k):(s,t) for k,t in scales.items() for s in range(1,r)}
    assert len(fixed_reps) == q-1
    print(typ,"q",q,"modulus coefficients low to high",coeff+(1,),
          "torus exponent/index",E,gcd(E,q-1))
    for j in range(1,f):
        def F(v,i=1):
            return pw(v,r**((j*i)%f))
        def times(g,h):
            x,t,i = g
            y,k,m = h
            return (add(x,mul(pw(t,E),F(y,i))),mul(t,F(k,i)),(i+m)%f)
        def inv(g):
            x,t,i = g
            return (F(neg(mul(pw(t,-E),x)),-i),F(pw(t,-1),-i),(-i)%f)
        def conj(g,h):
            return times(times(g,h),inv(g))
        A = (0,1,1)
        diffs = {add(z,neg(F(z))) for z in range(q)}
        assert len(diffs) == q//r
        z = next(z for z in range(q) if F(z) != z)
        d = add(z,neg(F(z)))
        s,t = fixed_reps[d]
        B = (0,t,0)
        h = (s,1,0)
        assert conj(B,h) == (d,1,0) and conj(A,h) == h
        assert times((z,1,0),inv((F(z),1,0))) == (d,1,0)
        c = conj(inv(B),A)
        c2 = conj(times(inv(B),(F(z),1,0)),A)
        assert c != c2 and times(inv(c),c2) == h
        row = conj(c,A)
        assert row == conj(c2,A)
        if j == 1:
            print("  (z,d,s,t)",(z,d,s,t),"columns",c,c2,"common output",row)
    print("  certified all",f-1,"generators;",q//r-1,
          "distinct nonzero root differences per generator")
```
