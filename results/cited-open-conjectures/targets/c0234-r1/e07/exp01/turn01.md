```python
import math
import sympy as S

s, z = S.symbols("s z")
X = S.Poly(s, s, domain=S.QQ)
Z = S.Poly(z, z, domain=S.QQ)
I, O = Z**0, 0*Z
B = (X-1)**5

def inz(P):
    return S.Poly.from_dict({(2*i,): a for (i,), a in P.terms()}, z, domain=S.QQ)

def construct(c):
    H = c*c/(1+c)
    D = c*X**0
    def F():
        return X*(H*X**5-D)*D + H
    for j in range(1, 5):
        D -= F().shift(1).nth(j)/(H-2*c) * (X-1)**j
        assert all(F().shift(1).nth(i) == 0 for i in range(j+1))
    C = F().exquo(B)
    M = (inz(1+X**6*(H*X**5-D)), Z**11*inz(B),
         Z**11*inz(C), inz(1+X**6*D))
    a,b,d,e = M
    assert a*e-b*d == I
    word = []
    for j in range(22):
        active, passive = (a,d) if j%2 == 0 else (d,a)
        if (active.degree(), passive.degree()) != (22-j, 21-j):
            return D, None, (j, active.degree(), passive.degree())
        u = active.LC()/passive.LC()
        word.append(u)
        if j%2 == 0:
            a,b = a-u*Z*d, b-u*Z*e
        else:
            d,e = d-u*Z*a, e-u*Z*b
    assert (a,b,d,e) == (I,O,O,I) and all(word)
    for j,u in enumerate(word):
        if j%2 == 0:
            b,e = b+a*u*Z, e+d*u*Z
        else:
            a,d = a+b*u*Z, d+e*u*Z
    assert (a,b,d,e) == M
    return D, word, None

def replay(word, p=None):
    k = 18
    zero = (0,)*(k+1)
    L,R = list(zero),list(zero)
    V = []
    def red(v):
        return v if p is None else v%p
    for j,u in enumerate(word):
        if p is not None:
            u = int(u.p)*pow(int(u.q),-1,p)%p
        assert u
        left = j%2 == 0
        T = L if left else R
        V.append((j%2,tuple(T)))
        T[0] = red(T[0]+u)
        for i in range(2,k+1):
            rhs = R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2]
            T[i] = red(rhs-(R[i] if left else L[i]))
            if left and i == 2:
                L[1] = L[2]
    endpoint = (tuple(L),tuple(R))
    residuals = []
    for j in range(len(V)):
        A,T = V[j][1],V[(j+1)%len(V)][1]
        l,r = (A,T) if j%2 == 0 else (T,A)
        assert l[1] == l[2] and r[1] == 0
        for i in range(2,k+1):
            rhs = r[0]*l[i-2] if i%4 in (2,3) else l[0]*r[i-2]
            residuals.append(red(l[i]+r[i]-rhs))
    assert endpoint == (zero,zero) and not any(residuals)
    assert len(set(V)) == 22
    return (len(residuals), len(set(V)), "both endpoints zero")

def parts(word):
    return {abs(int(a)) for w in word for a in (w.p,w.q) if abs(a)>1}

def factor_support(nums):
    nums = set(nums)
    while True:
        pair = next(((a,b,math.gcd(a,b)) for a in nums for b in nums
                     if a<b and math.gcd(a,b)>1), None)
        if pair is None:
            break
        a,b,g = pair
        nums.difference_update((a,b))
        nums.update(x for x in (a//g,b//g,g) if x>1)
    factors = {int(f) for n in nums for f in S.factorint(n,limit=5000)}
    return sorted(f for f in factors if S.isprime(f)), sorted(f for f in factors if not S.isprime(f))

Q = S.Rational
params = list(dict.fromkeys([Q(1), Q(-1,2), Q(2), Q(-3), Q(1,2), Q(-3,2)]
              + [Q(i) for i in range(3,12)] + [Q(-i) for i in range(4,9)]
              + [Q(i,3) for i in (-5,-4,-2,-1,1,2,4,5)]))
good = []
common = 0
for c in params:
    D,w,fail = construct(c)
    if fail is not None:
        print("c",c,"failed at (number peeled, active degree, passive degree)",fail)
        continue
    cert = replay(w)
    bad = math.lcm(*parts(w))
    common = math.gcd(common,bad)
    good.append((c,D,w,bad))
    print("c",c,"peels",len(w),"replay",cert,"bad primes <=23",
          [p for p in S.primerange(2,24) if bad%p==0])

if good:
    best = min(good,key=lambda t:sum(len(str(w)) for w in t[2]))
    for c,D,w,bad in {t[0]:t for t in (good[0],best)}.values():
        print("DETAIL c =",c,"; D(1+x) ascending =",list(reversed(D.shift(1).all_coeffs())))
        print("word =", ",".join(map(str,w)))
        print("exceptional support (primes, unresolved composite factors) =",factor_support(parts(w)))
        p = next(p for p in S.primerange(5,10000) if bad%p)
        print("example p =",p,"word =", [int(a.p)*pow(int(a.q),-1,p)%p for a in w],
              "replay =",replay(w,p))
    print("common exceptional prime support =",factor_support({common} if common>1 else set()))
    for p in (5,7,11,13,17,19):
        t = next((t for t in good if t[3]%p),None)
        if t:
            print("p =",p,"c =",t[0],"increments =",
                  [int(a.p)*pow(int(a.q),-1,p)%p for a in t[2]],"replay =",replay(t[2],p))
```
