```python
from collections import Counter
from itertools import product
from math import gcd, isqrt
import numpy as np

def cycles(gens):
    unseen = set(range(len(gens[0])))
    parts = []
    while unseen:
        x = unseen.pop()
        part, stack = {x}, [x]
        while stack:
            x = stack.pop()
            for g in gens:
                y = int(g[x])
                if y in unseen:
                    unseen.remove(y)
                    part.add(y)
                    stack.append(y)
        parts.append(part)
    return parts

def composite(n):
    return n > 3 and any(n % j == 0 for j in range(2, isqrt(n)+1))

def field(p,e):
    q = p**e
    # Find a power basis in which X generates all nonzero elements.
    for coeff in product(range(p),repeat=e):
        if not coeff[0]:
            continue
        x, powers, seen = 1, [], set()
        while x and x not in seen:
            powers.append(x)
            seen.add(x)
            carry = x // p**(e-1)
            x = sum(((v-carry*c) % p)*p**i for i,(v,c) in
                    enumerate(zip([0]+[x//p**j % p for j in range(e-1)],coeff)))
        if x == 1 and len(powers) == q-1:
            break
    else:
        raise RuntimeError("no primitive modulus")
    P = np.arange(q,dtype=np.int32)
    add = np.zeros((q,q),dtype=np.int32)
    for i in range(e):
        v = (P//p**i) % p
        add += ((v[:,None]+v) % p)*p**i
    neg = np.argmin(add,axis=1)
    sub = add[:,neg]
    E = np.array(powers,dtype=np.int32)
    L = np.zeros(q,dtype=np.int32)
    L[E] = np.arange(q-1)
    mul = E[(L[:,None]+L) % (q-1)]
    mul[0,:] = mul[:,0] = 0
    inv = E[(-L) % (q-1)]
    inv[0] = 0
    def power(k):
        a = E[(L.astype(np.int64)*k) % (q-1)]
        a[0] = 0
        return a
    return add,sub,neg,mul,inv,power

def field_cases(p,e):
    q = p**e
    add,sub,neg,mul,inv,power = field(p,e)
    X = np.arange(q)
    I = np.arange(q+1)
    def ext(v):
        return np.append(v,q)
    def tr(c):
        return ext(add[X,c])
    def dil(c):
        return ext(mul[X,c])
    squares = set(map(int,mul[X[1:],X[1:]]))
    method_counts = Counter()
    pure = {}
    for j in range(1,e):
        g = gcd(e,j)
        f,r = e//g,p**g
        F = power(p**j)
        K0 = list(map(int,X[F==X]))
        assert len(K0)==r
        trace = np.zeros(q,dtype=np.int32)
        v = X
        for _ in range(f):
            trace = add[trace,v]
            v = F[v]
        t = int(np.flatnonzero(trace==1)[0])
        alpha = ext(add[F,t])
        af = I
        for _ in range(f):
            af = alpha[af]
        assert np.array_equal(af,tr(1))
        Uorbs = cycles([alpha]+[tr(c) for c in K0])
        actual = Counter(map(len,Uorbs))
        expected = Counter({1:1})
        exact_period = {}
        for m in range(1,f+1):
            if f%m:
                continue
            fixed_cosets = r**(m-1) if (f//m)%p else 0
            exact_period[m] = fixed_cosets-sum(z for d,z in exact_period.items() if m%d==0)
            assert exact_period[m]>=0 and exact_period[m]%m==0
            if exact_period[m]:
                expected[r*m] += exact_period[m]//m
        assert actual==expected,(p,e,j,actual,expected)

        if f%p==0:
            z = int(np.flatnonzero(sub[X,F]==1)[0])
            a,b,h = tr(z),I,tr(1)
            method = "trace-zero fixed translation"
        elif f%2:
            z = next(x for x in range(q) if F[x]!=x)
            d = sub[z,F[z]]
            c = next(c for c in K0 if c and mul[d,inv[c]] in squares)
            a,b,h = tr(z),dil(mul[d,inv[c]]),tr(c)
            method = "match subfield square class"
        else:
            c = int(neg[1])
            assert p%2 and c in squares and c!=1
            v = int(mul[sub[c,1],inv[f%p]])
            z = int(np.flatnonzero(sub[X,F]==sub[v,mul[sub[c,1],t]])[0])
            a,b,h = tr(z)[dil(c)],I,tr(v)
            method = "fixed square dilation"
        ia,ib,ialpha = map(np.argsort,(a,b,alpha))
        assert not np.array_equal(h,I) and np.array_equal(h[alpha],alpha[h])
        assert np.array_equal(a[alpha[ia[ialpha]]],b[h[ib]])
        method_counts[method] += 1

        if not composite(f):
            continue
        gens = [ext(F)]+[tr(c) for c in K0]+[dil(c) for c in K0 if c in squares]
        w = ext(neg[inv])
        w[0],w[q] = q,0
        orbs = cycles(gens+[w])
        R = power(r)
        def deg(x):
            y,d = int(R[x]),1
            while y!=x:
                d += 1
                y = int(R[y])
            return d
        index = 2 if p%2 and f%2 else 1
        gsize = r*(r*r-1)//index
        for O in orbs:
            x = next(iter(O))
            degree = 1 if x==q else deg(x)
            if degree==1:
                size = r+1
            elif degree==2:
                size = r*(r-1)
            else:
                y,z,w0 = R[x],R[R[x]],R[R[R[x]]]
                # Cross ratio with nonvanishing denominator also in degree three.
                lam = mul[mul[sub[w0,x],sub[y,z]],inv[mul[sub[w0,z],sub[y,x]]]]
                size = gsize*deg(lam)
            assert len(O)==size,(p,e,j,x,len(O),size)
        profile = dict(sorted(Counter(map(len,orbs)).items()))
        assert f not in pure or pure[f]==profile
        pure[f] = profile
    return method_counts,pure

def nonsplit(p,e):
    q,n = p**e,p**e+1
    d = gcd(2,q-1)
    pts = np.arange(n)
    out = Counter()
    exceptional = []
    for j in range(e):
        f = e//gcd(e,j)
        r = p**gcd(e,j)
        for k in {p**j % n,(-p**j) % n}:
            if pow(k,f,n)!=1:
                continue
            assert f%2==1 and gcd(k-1,n)==r+1
            S = sum(pow(k,i,n) for i in range(f))%n
            M = d*n//(r+1)
            for t in range(n):
                u = t*S % n
                if not u or not composite(f*n//gcd(n,u)):
                    continue
                # C_T(alpha) translations have step M; reflections have
                # determinant square and commute precisely under these congruences.
                b0 = next((b for b in range((q//2)%d,n,d)
                           if ((k-1)*b+2*t)%n==0),None)
                # Reduce to translation cosets; only the orbit of zero is needed.
                seen,stack = {0},[0]
                while stack:
                    x = stack.pop()
                    ys = [(k*x+t)%M]
                    if b0 is not None:
                        ys.append((b0-x)%M)
                    for y in ys:
                        if y not in seen:
                            seen.add(y)
                            stack.append(y)
                transitive = len(seen)==M
                expected = (f==1 and (d==1 or t%2==1)) or (q==8 and f==3)
                assert transitive==expected,(q,j,k,t,u,M,b0)
                out[f==1,transitive] += 1
                if not transitive:
                    continue
                alpha = (k*pts+t)%n
                if f==1:
                    # An inverter in T; h = alpha^{-2} is a square-determinant translation.
                    a = ((q//2)%d-pts)%n
                    h = (pts-2*t)%n
                    assert (2*t)%d==0
                else:
                    a = (pts+1)%n
                    h = (pts+1-k)%n
                    exceptional.append((j,k,t,u))
                assert not np.array_equal(h,pts)
                assert np.array_equal(alpha[h],h[alpha])
                assert np.array_equal(a[alpha[np.argsort(a)[np.argsort(alpha)]]],h)
    return out,exceptional

totU,totN = Counter(),Counter()
for p,e in [(2,i) for i in range(2,11)]+[(3,i) for i in range(2,7)]+[
            (5,2),(5,3),(5,4),(7,2),(7,3),(11,2)]:
    u,pure = field_cases(p,e)
    totU.update(u)
    if pure:
        print("pure field q; f -> {H-orbit size:multiplicity}",p**e,pure)
    n,ex = nonsplit(p,e)
    totN.update(n)
    if ex:
        print("transitive nonsplit with field part: q;(j,k,t,alpha^f translation)",p**e,ex)
print("unipotent field-generator cases, verified certificates and full orbit profiles:",dict(totU))
print("nonsplit cyclic parameters (not class counts), (f==1,transitive):",dict(totN))
```
