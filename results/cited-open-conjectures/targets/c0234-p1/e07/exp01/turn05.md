```python
from math import comb
from collections import Counter
from sympy import Poly, symbols

b = symbols("b")

def symbolic_word(p):
    B = Poly(b, b, modulus=p)
    I, O = B**0, B-B
    h, t = B+1, B+2
    K = t**9

    # C[j]/K is [z^j]c. Keep polynomial numerators to avoid
    # representation-dependent equality of rational functions.
    e, N = [0,1,3,5,7,9], [I]
    for j in range(1,6):
        d = e[j]-1
        v = B*sum(comb(7,j-i)*N[i]*t**(d-e[i]) for i in range(j))
        v -= h*sum(N[i]*N[k]*t**(d-e[i]-e[k])
                   for i in range(j) for k in range(j) if i+k in (j-1,j))
        N.append(v)
    C = [n*t**(9-d) for n,d in zip(N,e)]
    for j in range(6):
        coeff = K**2 if j == 0 else O
        coeff += B*K*sum(comb(7,j-i)*C[i] for i in range(j+1))
        coeff -= h*sum(C[i]*C[k] for i in range(j+1) for k in range(j+1)
                       if i+k in (j-1,j))
        assert coeff.is_zero

    def reduce_row(row, den):
        assert not den.is_zero
        g = den
        for f in row:
            g = g.gcd(f)
        den = den.exquo(g)
        s = pow(int(den.LC())%p,-1,p)
        return [s*f.exquo(g) for f in row], s*den

    def fraction(n,d):
        row,den = reduce_row([n],d)
        return row[0],den

    a, ad = [(-1)**i*comb(6,i)*I for i in range(7)], I
    cy = [sum(comb(j,i)*(-1)**(j-i)*C[j] for j in range(i,6))
          for i in range(6)]
    v, vd = reduce_row([-h*x for x in cy]+[K*B],K)
    rev = []
    for j in range(13,0,-1):
        al,vl = a[-1],v[-1]
        if al.is_zero or vl.is_zero:
            print("p =",p,"identically failed peel at letter",j,
                  "(zero A pivot, zero P pivot) =", (al.is_zero,vl.is_zero))
            return None
        if j%2:
            rev.append(fraction(vl*ad,al*vd))
            row = [al*x-vl*y for x,y in zip(v,a)]
            assert row.pop().is_zero
            v,vd = reduce_row(row,al*vd)
        else:
            rev.append(fraction(al*vd,vl*ad))
            row = [vl*x-al*y for x,y in zip(a,[O]+v)]
            assert row.pop().is_zero
            a,ad = reduce_row(row,vl*ad)
    assert a == [ad] and v == []
    w = rev[::-1]
    word = w+[fraction(n,d*h) if i%2 == 0 else fraction(n*h,d)
              for i,(n,d) in enumerate(w)]
    tests = {B,h,t} | {f for pair in word for f in pair}
    factors = {tuple(int(x)%p for x in g.monic().all_coeffs())
               for f in tests for g,_ in f.factor_list()[1]}
    hist = Counter(len(g)-1 for g in factors)
    print("p =",p,"direct peel excluded factor degrees:counts =",sorted(hist.items()),
          flush=True)
    return word, hist

def extension(p, modulus, word, hist):
    d = len(modulus)-1
    s = symbols("s")
    assert modulus[-1] == 1
    assert Poly.from_list(modulus[::-1],s,modulus=p).is_irreducible
    q = p**d
    coords = [tuple(x//p**i%p for i in range(d)) for x in range(q)]
    def enc(v):
        return sum((x%p)*p**i for i,x in enumerate(v))
    plus = [[enc([u+v for u,v in zip(x,y)]) for y in coords] for x in coords]
    neg = [enc([-u for u in x]) for x in coords]
    def mul(x,y):
        v = [0]*(2*d-1)
        for i in range(d):
            for j in range(d):
                v[i+j] += x[i]*y[j]
        for k in range(2*d-2,d-1,-1):
            for i in range(d):
                v[k-d+i] -= v[k]*modulus[i]
        return enc(v[:d])
    times = [[mul(x,y) for y in coords] for x in coords]
    inv = [None]+[row.index(1) for row in times[1:]]
    def val(f,u):
        a = 0
        for v in f.all_coeffs():
            a = plus[times[a][u]][int(v)%p]
        return a

    legal, first = [], None
    for u in range(q):
        if u in {0,(-1)%p,(-2)%p}:
            continue
        nd = [(val(n,u),val(dn,u)) for n,dn in word]
        if not all(n and dn for n,dn in nd):
            continue
        letters = [times[n][inv[dn]] for n,dn in nd]
        for k in (21,22):
            L,R = [0]*(k+1),[0]*(k+1)
            seen = [set(),set()]
            for i,x in enumerate(letters):
                a,fixed = (L,R) if i%2 == 0 else (R,L)
                a[0] = plus[a[0]][x]
                for j in range(2,k+1):
                    rhs = times[R[0]][L[j-2]] if j%4 in (2,3) else times[L[0]][R[j-2]]
                    a[j] = plus[rhs][neg[fixed[j]]]
                    if j == 2 and i%2 == 0:
                        L[1] = L[2]
                assert L[1] == L[2] and R[1] == 0
                assert all(plus[L[j]][R[j]] == (times[R[0]][L[j-2]] if j%4 in (2,3)
                                                 else times[L[0]][R[j-2]])
                           for j in range(2,k+1))
                seen[i%2].add(tuple(a))
            assert not any(L+R) and [len(S) for S in seen] == [13,13]
        legal.append(u)
        if first is None:
            first = (u,letters[:13],letters[13:])
    assert len(legal) == q-sum(i*n for i,n in hist.items() if d%i == 0)
    print("q =",q,"modulus ascending =",modulus,"legal b codes =",legal,
          "first (b,half,tail) =",first,flush=True)

for p in (2,7,3,5):
    result = symbolic_word(p)
    if p == 3:
        extension(p,[1,0,1],*result)
        extension(p,[-1,-1,0,1],*result)
    if p == 5:
        extension(p,[2,0,1],*result)
```
