```python
from collections import Counter
from math import comb
import sympy as sp
from sympy.polys.fields import field

def generic_test(p):
    K, b = field("b", sp.GF(p))
    zero, one = K.zero, K.one
    h = b + one

    def trim(v):
        while v and not v[-1]:
            v.pop()
        return v

    def add(a, t, d, shift=0):
        v = a[:] + [zero]*max(0, len(d)+shift-len(a))
        for i, x in enumerate(d, shift):
            v[i] += t*x
        return trim(v)

    def mul(a, d):
        v = [zero]*(len(a)+len(d))
        for i,x in enumerate(a):
            for j,y in enumerate(d):
                v[i+j] += x*y
        return trim(v)

    T = [one*(comb(5,i)%p) for i in range(6)]
    s = [one]
    for j in range(1,5):
        e = mul([one,one],mul(s,add([b*x for x in T],-h,s)))
        s.append((e[j] if j<len(e) else zero)/(b+2*one))
    c = trim([sum((s[i]*(comb(i,j)*(-1)**(i-j)%p) for i in range(j,5)),zero)
              for j in range(5)])
    A = [x*(-1)**i for i,x in enumerate(T)]
    B = add([zero]*5+[b],-h,c)
    F = add([one],one,mul(c,B),1)
    D = [zero]*max(0,len(F)-5)
    while len(F)>=6:
        i = len(F)-6
        D[i] = F[-1]/A[-1]
        F = add(F,-D[i],A,i)
    assert not F
    C = c
    rev = []
    for j in range(11,0,-1):
        if len(A)!=j//2+1 or len(B)!=(j+1)//2:
            print("p",p,"generic peel failed at",j,"lengths A,B",len(A),len(B))
            return
        if j%2:
            t = B[-1]/A[-1]
            B,D = add(B,-t,A),add(D,-t,C,1)
        else:
            t = A[-1]/B[-1]
            A,C = add(A,-t,B,1),add(C,-t,D)
        rev.append(t)
    assert (A,B,C,D)==([one],[],[],[one])
    w = rev[::-1]
    word = w+[x*h if i%2 else x/h for i,x in enumerate(w)]

    # Away from these irreducibles the entire word specializes legally.
    factors = set()
    for x in word+[b,h,b+2*one]:
        for f in (x.numer,x.denom):
            factors.update(d.monic() for d,_ in f.factor_list()[1])
    degs = Counter(int(d.degree()) for d in factors)
    tot = sum(j*m for j,m in degs.items())
    print("p",p,"irreducible degrees and multiplicities",sorted(degs.items()),
          "squarefree obstruction degree",tot)
    small = []
    for e in range(1,30):
        q = p**e
        if q>tot and e>3:
            break
        good = q-sum(j*m for j,m in degs.items() if e%j==0)
        small.append((q,good))
    print("q, exact admissible b counts:",small)
    print("low-degree excluded factors:",
          sorted(str(d.as_expr()) for d in factors if d.degree()<=3))

for p in (2,3,7):
    generic_test(p)
```
