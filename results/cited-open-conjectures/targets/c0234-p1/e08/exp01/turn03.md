```python
from collections import Counter
from sympy import primerange

def arithmetic(p, e, modulus):
    q = p**e
    if e == 1:
        return (q, lambda a,b:(a+b)%p, lambda a,b:(a-b)%p,
                lambda a,b:a*b%p, lambda a:pow(a,-1,p), lambda a,j:pow(a,j,p))
    def add(a,b):
        if p == 2:
            return a ^ b
        c, k = 0, 1
        while a or b:
            c += ((a%p+b%p)%p)*k
            a, b, k = a//p, b//p, k*p
        return c
    def neg(a):
        if p == 2:
            return a
        c, k = 0, 1
        while a:
            c += ((-a)%p)*k
            a, k = a//p,k*p
        return c
    corr = [0]
    for _ in range(1,p):
        corr.append(add(corr[-1],neg(modulus-q)))
    exp, log, a = [], [-1]*q, 1
    while log[a] == -1:
        log[a] = len(exp)
        exp.append(a)
        a = add(a*p%q,corr[a//(q//p)])
    assert a == 1 and len(exp) == q-1
    exp *= 2
    return (q,add,lambda a,b:add(a,neg(b)),
            lambda a,b:exp[log[a]+log[b]] if a and b else 0,
            lambda a:exp[q-1-log[a]] if a else 1//0,
            lambda a,j:exp[log[a]*j%(q-1)] if a else int(j==0))

def canonical(p,e,modulus):
    q,add,sub,mul,inv,powq = arithmetic(p,e,modulus)
    fibers = {}
    for u in range(q):
        fibers.setdefault(mul(u,sub(u,1)),[]).append(u)
    ts = [t for t in range(1,q) if powq(t,17) in fibers][:8]
    assert len(ts) == 8
    A = [1]
    for t in ts:
        A = [sub(a,mul(t,b)) for a,b in zip(A+[0],[0]+A)]
    terms = []
    for t in ts:
        den = t
        for z in ts:
            if z != t:
                den = mul(den,sub(t,z))
        b, basis = 0, []
        for j in range(8):
            b = add(A[j],mul(t,b))
            basis.append(mul(inv(den),b))
        us = fibers[powq(t,17)]
        terms.append([[mul(u,b) for b in basis] for u in (us[0],us[-1])])

    for mask in range(256):
        c = [0]*8
        for i in range(8):
            c = list(map(add,c,terms[i][(mask>>i)&1]))
        a, b, rev = A[:], [sub(0,z) for z in c]+[1], []
        for j in range(17,0,-1):
            if not (a[-1] and b[-1]):
                break
            if j%2:
                w = mul(b[-1],inv(a[-1]))
                b = [sub(z,mul(w,v)) for z,v in zip(b,a)]
                assert b.pop() == 0
            else:
                w = mul(a[-1],inv(b[-1]))
                a = [sub(z,mul(w,v)) for z,v in zip(a,[0]+b)]
                assert a.pop() == 0
            rev.append(w)
        else:
            assert a==[1] and not b
            word = rev[::-1]
            for k in (29,30):
                L,R = [0]*(k+1),[0]*(k+1)
                seen = [set(),set()]
                for j,w in enumerate(word*2):
                    s = j%2
                    v,f = (R,L) if s else (L,R)
                    seen[s].add(tuple(v))
                    v[0] = add(v[0],w)
                    for i in range(2,k+1):
                        rhs = mul(R[0],L[i-2]) if i%4 >= 2 else mul(L[0],R[i-2])
                        v[i] = sub(rhs,f[i])
                        if i==2 and not s:
                            L[1] = L[2]
                    assert L[1]==L[2] and R[1]==0 and w!=0
                    assert all(add(L[i],R[i]) == (mul(R[0],L[i-2]) if i%4 >= 2
                               else mul(L[0],R[i-2])) for i in range(2,k+1))
                assert not any(L+R) and [len(s) for s in seen] == [17,17]
            return mask,ts,word
    return None

hist = Counter()
exceptions = []
for p in map(int,primerange(17,2143)):
    result = canonical(p,1,None)
    if result is None:
        exceptions.append((p,None))
        continue
    mask,ts,w = result
    hist[mask] += 1
    if mask:
        exceptions.append((p,mask))
    if p == 19:
        print("canonical F19, mask/t/half:",result)
print("prime count by first legal mask:",sorted(hist.items()))
print("exceptions to mask zero:",exceptions)
for p,e,modulus in [(2,5,37),(2,7,131),(2,11,2053),(3,3,34),(3,5,250)]:
    result = canonical(p,e,modulus)
    print("extension q, modulus, mask/t/half:",p**e,modulus,result)

m = 8
D = 2*m + 2*(m+1)**2 + (2*m+1)*m*(m+1)
print("D; cutoff margins at 2142,2143:",D,[(q-D)**2-4*m*m*q for q in (2142,2143)])
```
