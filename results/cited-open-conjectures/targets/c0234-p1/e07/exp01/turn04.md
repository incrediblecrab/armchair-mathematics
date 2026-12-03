```python
from math import comb
from itertools import product
from sympy import GF, Poly, symbols
from sympy.polys.fields import field

def generic_peel(p):
    K, b = field("b", GF(p))
    h, t = b + 1, b + 2
    cz = [K.one]
    for j in range(1, 6):
        v = b * sum(comb(7, j-i)*x for i, x in enumerate(cz))
        v -= h * sum(x*y for i, x in enumerate(cz) for k, y in enumerate(cz)
                     if i+k in (j-1, j))
        cz.append(v/t)
    c = [sum(comb(j, i)*(-1)**(j-i)*cz[j] for j in range(i, 6))
         for i in range(6)]
    A = [K((-1)**i*comb(6, i)) for i in range(7)]
    P = [-h*x for x in c] + [b]
    a, v, rev = A[:], P[:], []
    for j in range(13, 0, -1):
        if not a[-1] or not v[-1]:
            print("p =", p, "generic peel fails at letter", j,
                  "leading coefficients zero (A,P):", (not a[-1], not v[-1]))
            return
        if j % 2:
            u = v[-1]/a[-1]
            v = [x-u*y for x,y in zip(v,a)]
            assert not v.pop()
        else:
            u = a[-1]/v[-1]
            a = [x-u*y for x,y in zip(a,[K.zero]+v)]
            assert not a.pop()
        rev.append(u)
    assert a == [K.one] and v == []
    w = rev[::-1]
    word = w + [x/h if i%2 == 0 else x*h for i,x in enumerate(w)]

    # Rebuild the half-product including its lower row.
    aa, dd = [K.one]+[K.zero]*6, [K.one]+[K.zero]*6
    pp, cc = [K.zero]*7, [K.zero]*7
    for i,x in enumerate(w):
        if i%2 == 0:
            pp = [s+x*t for s,t in zip(pp,aa)]
            dd = [s+x*t for s,t in zip(dd,[K.zero]+cc)]
        else:
            aa = [s+x*t for s,t in zip(aa,[K.zero]+pp)]
            cc = [s+x*t for s,t in zip(cc,dd)]
    assert (aa,pp,cc) == (A,P,c+[K.zero])

    var = symbols("b")
    polys = {f for x in word+[b,h,t] for f in (x.numer,x.denom)}
    factors = {tuple(int(v)%p for v in g.monic().all_coeffs())
               for f in polys
               for g,_ in Poly(f.as_expr(),var,modulus=p).factor_list()[1]}
    print("p =", p, "excluded monic factors (descending coefficients):",
          sorted(factors,key=lambda v:(len(v),v)),flush=True)
    return word

def extension_witness(p, word, modulus):
    s, var = symbols("s b")
    M = Poly(modulus,s,modulus=p)
    assert M.is_irreducible
    zero = Poly(0,s,modulus=p)
    def val(f, b):
        a = zero
        for coef in Poly(f.as_expr(),var,modulus=p).all_coeffs():
            a = (a*b+int(coef)).rem(M)
        return a
    def encode(a):
        return sum((int(a.nth(i))%p)*p**i for i in range(M.degree()))
    legal = []
    first = None
    for coeff in product(range(p),repeat=M.degree()):
        b = Poly.from_list(coeff,s,modulus=p)
        vals = [(val(x.numer,b),val(x.denom,b)) for x in word]
        if not all(n and d for n,d in vals):
            continue
        v = [(n*d.invert(M)).rem(M) for n,d in vals]
        for k in (21,22):
            L,R = [zero]*(k+1),[zero]*(k+1)
            seen = [set(),set()]
            for i,x in enumerate(v):
                a,fixed = (L,R) if i%2 == 0 else (R,L)
                a[0] = (a[0]+x).rem(M)
                for j in range(2,k+1):
                    rhs = R[0]*L[j-2] if j%4 in (2,3) else L[0]*R[j-2]
                    a[j] = (rhs-fixed[j]).rem(M)
                    if j == 2 and i%2 == 0:
                        L[1] = L[2]
                seen[i%2].add(tuple(map(encode,a)))
            assert not any(L+R) and [len(S) for S in seen] == [13,13]
        legal.append(encode(b))
        if first is None:
            first = (encode(b),tuple(map(encode,v[:13])),tuple(map(encode,v[13:])))
    print("modulus",M.as_expr(),"over F",p,"legal b codes:",sorted(legal),
          "first (b,half,tail):",first,flush=True)

s = symbols("s")
for p in (2,7,3,5):
    word = generic_peel(p)
    if p == 3:
        extension_witness(p,word,s**2+1)
        extension_witness(p,word,s**3-s-1)
    if p == 5:
        extension_witness(p,word,s**2+2)
```
