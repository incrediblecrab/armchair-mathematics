```python
from math import comb
from collections import Counter

class Field:
    def __init__(self, p, e):
        self.p, self.q = p, q = p**e
        top = q // p
        def rawadd(a, b):
            c, place = 0, 1
            while a or b:
                c += ((a % p + b % p) % p) * place
                a, b, place = a//p, b//p, place*p
            return c
        for code in range(1, q):
            if code % p == 0:
                continue
            coeff = [(code // p**i) % p for i in range(e)]
            red = [sum((-h*c % p)*p**i for i,c in enumerate(coeff)) for h in range(p)]
            powers = []
            x = 1
            while True:
                powers.append(x)
                x = rawadd((x % top)*p, red[x//top])
                if x == 1:
                    break
            if len(powers) == q-1:
                break
        else:
            raise AssertionError("no primitive modulus")
        self.modulus = coeff + [1]
        self.exp = powers * 2
        self.log = [None]*q
        for i,x in enumerate(powers):
            self.log[x] = i
        self.oneplus = [rawadd(1,x) for x in powers]
    def mul(self, a, b):
        return self.exp[self.log[a]+self.log[b]] if a and b else 0
    def add(self, a, b):
        if not a or not b:
            return a or b
        return self.mul(a, self.oneplus[(self.log[b]-self.log[a]) % (self.q-1)])
    def neg(self, a):
        return self.mul(self.p-1, a)
    def sub(self, a, b):
        return self.add(a, self.neg(b))
    def div(self, a, b):
        assert b
        return self.exp[(self.log[a]-self.log[b]) % (self.q-1)] if a else 0
    def total(self, xs):
        v = 0
        for x in xs:
            v = self.add(v,x)
        return v

def family(F, d):
    p, add, sub, mul, div, total = F.p, F.add, F.sub, F.mul, F.div, F.total
    s = mul(d,d)
    h, der = sub(1,s), add(1,s)
    if not d or not h or not der:
        return None, "inadmissible"
    e = [1]
    for j in range(1,9):
        quad = total(mul(e[i],e[j-i]) for i in range(1,j))
        lin = total(mul(comb(10,j-i)%p,e[i]) for i in range(j))
        e.append(div(F.neg(add(mul(s,quad),mul(h,lin))),der))
    E = [total(mul(((-1)**(j-i)*comb(j,i))%p,e[j]) for j in range(i,9))
         for i in range(9)]
    b = [((-1)**i*comb(9,i))%p for i in range(10)]
    D = [add(mul(d,x),mul(sub(1,mul(d,E[0])),y)) for x,y in zip(E+[0],b)]
    A, P = D+[div(h,d)], b[:]
    assert D[0] == 1
    w = []
    for j in range(20,0,-1):
        if not A[-1] or not P[-1]:
            return None, j
        if j%2:
            t = div(P[-1],A[-1])
            P = [sub(x,mul(t,y)) for x,y in zip(P[:-1],A)]
        else:
            t = div(A[-1],P[-1])
            A = [A[0]]+[sub(x,mul(t,y)) for x,y in zip(A[1:-1],P)]
        w.append(t)
    assert A == [1] and P == []
    return w[::-1], "success"

def replay(word, add, sub, mul):
    assert len(word) == 40 and all(word)
    L, R = [0]*37, [0]*37
    seen = [[set(),set()] for k in (35,36)]
    for j,t in enumerate(word):
        side = j%2
        v,other = (R,L) if side else (L,R)
        for z,k in enumerate((35,36)):
            seen[z][side].add(tuple(v[:k+1]))
        v[0] = add(v[0],t)
        for i in range(2,37):
            rhs = mul(R[0],L[i-2]) if i%4 >= 2 else mul(L[0],R[i-2])
            v[i] = sub(rhs,other[i])
            if i == 2 and not side:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all(add(L[i],R[i]) == (mul(R[0],L[i-2]) if i%4 >= 2 else mul(L[0],R[i-2]))
                   for i in range(2,37))
    return not any(L+R), [tuple(map(len,row)) for row in seen]

# Direct characteristic-five lift.
F = Field(5,1)
seed = [2,1,1,3]
word = (seed+[F.neg(x) for x in seed])*5
print("char 5, seed",seed,"replay",replay(word,F.add,F.sub,F.mul))

# Direct symbolic characteristic-two certificates, in F_2[T] (bit-polynomial encoding).
def xor(a,b):
    return a^b
def pmul(a,b):
    c = 0
    while b:
        if b&1:
            c ^= a
        a,b = a<<1,b>>1
    return c
for n in (10,20):
    for r in (1,2,4,8,16):
        for R in (1,2,4,8,16):
            for s in (1,3,7,15):
                if s*r+R != n:
                    continue
                half = ([2]+[1]*(r-1))*s + [3]+[1]*(R-1)
                ok, counts = replay(half*(40//n),xor,xor,pmul)
                if ok:
                    print("char 2 symbolic: n,r,R,s",n,r,R,s,"counts",counts)

for p,emax in ((3,7),(7,4)):
    successes = []
    for e in range(1,emax+1):
        q = p**e
        if q < 4:
            continue
        inherited = next((f for f in successes if e%f == 0),None)
        if inherited:
            print("q",q,"inherits from",p**inherited)
            continue
        if (q-1)%10 == 0:
            print("q",q,"covered by 40 dividing 4(q-1)")
            continue
        F = Field(p,e)
        hist = Counter()
        first = None
        for d in range(q):
            w, status = family(F,d)
            hist[status] += 1
            if w is not None and first is None:
                cert = replay(w+[F.neg(x) for x in w],F.add,F.sub,F.mul)
                assert cert == (True,[(20,20),(20,20)])
                first = (d,w,cert)
        print("q",q,"modulus constant first",F.modulus,"peel histogram",dict(hist),"first",first)
        if first:
            successes.append(e)
```
