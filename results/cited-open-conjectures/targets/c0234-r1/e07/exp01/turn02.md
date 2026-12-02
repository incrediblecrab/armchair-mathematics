```python
from math import comb
from collections import Counter
import sympy as S

# Field elements use base-p digits, constant coefficient first.
def field(p, modulus=None):
    if modulus is None:
        return p, lambda a,b:(a+b)%p, lambda a:(-a)%p, lambda a,b:a*b%p, lambda a:pow(a,-1,p)
    x = S.Symbol("x")
    assert S.Poly(sum(t*x**i for i,t in enumerate(modulus)), x, modulus=p).is_irreducible
    d = len(modulus)-1
    q = p**d
    digits = [[a//p**i%p for i in range(d)] for a in range(q)]
    def pack(v):
        return sum((a%p)*p**i for i,a in enumerate(v))
    def product(a,b):
        v = [0]*(2*d-1)
        for i,u in enumerate(digits[a]):
            for j,t in enumerate(digits[b]):
                v[i+j] += u*t
        for i in range(2*d-2,d-1,-1):
            for j,t in enumerate(modulus[:-1]):
                v[i-d+j] -= v[i]*t
        return pack(v[:d])
    A = [[pack([u+t for u,t in zip(digits[a],digits[b])]) for b in range(q)] for a in range(q)]
    P = [[product(a,b) for b in range(q)] for a in range(q)]
    N = [row.index(0) for row in A]
    J = [None]+[row.index(1) for row in P[1:]]
    return q, lambda a,b:A[a][b], lambda a:N[a], lambda a,b:P[a][b], lambda a:J[a]

def experiment(p, modulus=None):
    q, add, neg, mul, inv = field(p, modulus)
    def sub(a,b): return add(a,neg(b))
    def trim(v):
        while v and v[-1]==0: v.pop()
        return v
    def plus(v,w):
        t = [0]*max(len(v),len(w))
        t[:len(v)] = v
        for i,a in enumerate(w): t[i] = add(t[i],a)
        return trim(t)
    def sc(v,a): return trim([mul(a,b) for b in v])
    def minus(v,w): return plus(v,sc(w,neg(1)))
    def times(v,w):
        if not v or not w: return []
        t = [0]*(len(v)+len(w)-1)
        for i,a in enumerate(v):
            for j,b in enumerate(w):
                t[i+j] = add(t[i+j],mul(a,b))
        return trim(t)
    def sh(v,n): return [0]*n+v if v else []
    def inz(v):
        t = [0]*(2*len(v))
        t[::2] = v
        return trim(t)
    powers = [[1]]
    for j in range(5): powers.append(times(powers[-1],[neg(1),1]))
    B = powers[5]

    def test(c):
        assert c not in {0,neg(1),neg(2%p)}
        H = mul(mul(c,c),inv(add(1,c)))
        der = sub(H,add(c,c))
        D = [c]
        def F(): return plus([H],sh(times(minus(sh([H],5),D),D),1))
        for j in range(1,5):
            coeff = 0
            for i,a in enumerate(F()):
                if i>=j: coeff = add(coeff,mul(comb(i,j)%p,a))
            D = plus(D,sc(powers[j],neg(mul(coeff,inv(der)))))
        rem, C = F(), []
        while len(rem)>=len(B):
            shift, lc = len(rem)-len(B), rem[-1]
            C = plus(C,sh([lc],shift))
            rem = minus(rem,sh(sc(B,lc),shift))
        assert not rem
        M = (inz(plus([1],sh(minus(sh([H],5),D),6))),sh(inz(B),11),
             sh(inz(C),11),inz(plus([1],sh(D,6))))
        a,b,d,e = M
        assert minus(times(a,e),times(b,d)) == [1]
        w = []
        for j in range(22):
            v,t = (a,d) if j%2==0 else (d,a)
            if (len(v),len(t)) != (23-j,22-j):
                return None,j
            u = mul(v[-1],inv(t[-1]))
            w.append(u)
            if j%2==0: a,b = minus(a,sh(sc(d,u),1)),minus(b,sh(sc(e,u),1))
            else: d,e = minus(d,sh(sc(a,u),1)),minus(e,sh(sc(b,u),1))
        assert (a,b,d,e)==([1],[],[],[1]) and all(w)
        for j,u in enumerate(w):
            if j%2==0: b,e = plus(b,sh(sc(a,u),1)),plus(e,sh(sc(d,u),1))
            else: a,d = plus(a,sh(sc(b,u),1)),plus(d,sh(sc(e,u),1))
        assert (a,b,d,e)==M

        L,R = [0]*19,[0]*19
        V = []
        for j,u in enumerate(w):
            left = j%2==0
            T = L if left else R
            V.append((j%2,tuple(T)))
            T[0] = add(T[0],u)
            for i in range(2,19):
                rhs = mul(R[0],L[i-2]) if i%4>=2 else mul(L[0],R[i-2])
                T[i] = sub(rhs,R[i] if left else L[i])
                if left and i==2: T[1]=T[2]
        assert not any(L+R) and len(set(V))==22
        count = 0
        for j,(side,T) in enumerate(V):
            U = V[(j+1)%22][1]
            l,r = (T,U) if not side else (U,T)
            assert l[1]==l[2] and r[1]==0
            for i in range(2,19):
                rhs = mul(r[0],l[i-2]) if i%4>=2 else mul(l[0],r[i-2])
                assert add(l[i],r[i])==rhs
                count += 1
        assert count==374
        return w,22
    return q,test

for p,mod in [(7,None),(3,[1,0,1]),(2,[1,1,1]),(2,[1,1,0,1]),
              (3,[1,-1,0,1]),(2,[1,0,1,0,0,1]),(7,[1,0,1])]:
    q,test = experiment(p,mod)
    hist = Counter()
    first = None
    good = []
    for c in range(q):
        if c in {0,(-1)%p,(-2)%p}: continue
        w,j = test(c)
        hist[j] += 1
        if w is not None:
            good.append(c)
            if first is None: first=(c,w)
    print("q",q,"modulus",mod,"number peeled:counts",sorted(hist.items()),
          "successful c",good,"first (c,word)",first)

# Compress the rational certificate: cover the bad primes of c=1 by a
# small number of the other already-replayed rational parameters.
bad1 = [2,3,7,13,17,23,43,79,157,613,1381,2113,17053,34259,62171,3158759]
cs = [-3,3,-4,2,4,5,6,7,8,9,10,11,-5,-6,-7,-8]
remaining = set(bad1)-{2,3,7}
covers = {c:set() for c in cs}
for p in sorted(remaining):
    _,test = experiment(p)
    for c in cs:
        if c%p not in {0,p-1,p-2} and test(c%p)[0] is not None:
            covers[c].add(p)
while remaining:
    c = max(cs,key=lambda t:len(covers[t]&remaining))
    covered = covers[c]&remaining
    assert covered
    print("extra rational c",c,"covers remaining primes",sorted(covered))
    remaining -= covered
```
