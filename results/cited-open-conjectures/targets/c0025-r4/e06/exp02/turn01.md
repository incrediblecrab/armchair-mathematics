```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

def test(q):
    if q == 4:  # F_2[u]/(u^2+u+1)
        add = [[a ^ b for b in range(q)] for a in range(q)]
        def mult(a, b):
            v = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
            return v ^ (7 if v & 4 else 0)
    else:
        add = [[(a+b) % q for b in range(q)] for a in range(q)]
        def mult(a, b):
            return a*b % q
    mul = [[mult(a,b) for b in range(q)] for a in range(q)]
    neg = [row.index(0) for row in add]

    # E = F_q[z]/(z^2+s*z+t), encoded by i+q*j for i+j*z.
    s,t = next((s,t) for s,t in product(range(q), repeat=2)
               if all(add[add[mul[x][x]][mul[s][x]]][t] for x in range(q)))
    Q = q*q
    def emul(x,y):
        a,b,c,d = x%q,x//q,y%q,y//q
        bd = mul[b][d]
        lo = add[mul[a][c]][neg[mul[t][bd]]]
        hi = add[add[mul[a][d]][mul[b][c]]][neg[mul[s][bd]]]
        return lo+q*hi
    M = [[emul(x,y) for y in range(Q)] for x in range(Q)]
    S = [[add[x%q][y%q]+q*add[x//q][y//q] for y in range(Q)] for x in range(Q)]
    N = [row.index(0) for row in S]
    inv = [None]+[row.index(1) for row in M[1:]]
    def power(x,n):
        v = 1
        for _ in range(n):
            v = M[v][x]
        return v
    bar = [power(x,q) for x in range(Q)]
    assert [i for i in range(Q) if bar[i]==i] == list(range(q))

    def trim(v):
        while v and v[-1]==0:
            v.pop()
        return tuple(v)
    def pmul(f,g):
        if not f or not g:
            return ()
        v = [0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                v[i+j] = S[v[i+j]][M[a][b]]
        return tuple(v)
    def divrem(f,g):
        v = list(f)
        h = [0]*max(0,len(f)-len(g)+1)
        while len(v)>=len(g):
            k = len(v)-len(g)
            a = h[k] = M[v[-1]][inv[g[-1]]]
            for j,b in enumerate(g):
                v[k+j] = S[v[k+j]][N[M[a][b]]]
            while v and not v[-1]:
                v.pop()
        return trim(h),tuple(v)
    def gcd(f,g):
        while g:
            f,g = g,divrem(f,g)[1]
        return tuple(M[x][inv[f[-1]]] for x in f)

    # Over E, A becomes A direct-sum bar(A). For nonscalar A these
    # are cyclic, so their invariant factors are the gcd and the lcm.
    @cache
    def linear(tr,det,scalar):
        if scalar is not None:
            f = (N[scalar],1)
            if bar[scalar]==scalar:
                return (f,)*4
            return (pmul(f,(N[bar[scalar]],1)),)*2
        f = (det,N[tr],1)
        g = tuple(bar[x] for x in f)
        h = gcd(f,g)
        quot,rem = divrem(f,h)
        assert not rem
        return tuple(p for p in (h,pmul(quot,g)) if len(p)>1)

    # Over E, A*sigma is similar to [[0,B],[I,0]], B=A*bar(A).
    # Thus substitute X^2 for X in each invariant factor of B.
    L,F = Counter(),Counter()
    for a,b,c,d in product(range(Q), repeat=4):
        det = S[M[a][d]][N[M[b][c]]]
        if M[det][bar[det]] != 1:
            continue
        L[linear(S[a][d],det,a if a==d and b==c==0 else None)] += 1
        e = S[M[a][bar[a]]][M[b][bar[c]]]
        f = S[M[a][bar[b]]][M[b][bar[d]]]
        g = S[M[c][bar[a]]][M[d][bar[c]]]
        h = S[M[c][bar[b]]][M[d][bar[d]]]
        tr = S[e][h]
        assert tr < q
        if e==h and f==g==0:
            assert e < q
            F[((N[e],0,1),)*2] += 1
        else:
            F[((1,0,N[tr],0,1),)] += 1
    H = L+F
    gl2 = (Q*Q-1)*(Q*Q-Q)
    assert L.total()==F.total()==gl2//(q-1)

    # Independently enumerate the ambient elementary divisors.
    irr = []
    for deg in range(1,5):
        for coeff in product(range(q),repeat=deg):
            p = coeff+(1,)
            if coeff[0] and all(divrem(p,f)[1] for f in irr if 2*(len(f)-1)<=deg):
                irr.append(p)
    def partitions(n,lo=1):
        if n==0:
            yield ()
        for a in range(lo,n+1):
            for rest in partitions(n-a,a):
                yield (a,)+rest
    def types(rem,start):
        if rem==0:
            yield ()
        for i in range(start,len(irr)):
            f = irr[i]
            deg = len(f)-1
            if deg>rem:
                break
            for m in range(1,rem//deg+1):
                for part in partitions(m):
                    for rest in types(rem-deg*m,i+1):
                        yield ((f,part),)+rest

    gl4 = prod(q**4-q**i for i in range(4))
    sl = gl4//(q-1)
    degree = sl//H.total()
    sizes,eds = {},{}
    cubic = 0
    for ty in types(4,0):
        k = max(len(part) for f,part in ty)
        factors = [(1,)]*k
        cent = 1
        for f,part in ty:
            r = q**(len(f)-1)
            counts = Counter(part).values()
            exp = sum(min(a,b) for a in part for b in part)
            exp -= sum(m*(m+1)//2 for m in counts)
            cent *= r**exp * prod(r**j-1 for m in counts for j in range(1,m+1))
            for i,a in enumerate(part,k-len(part)):
                for _ in range(a):
                    factors[i] = pmul(factors[i],f)
        det = 1
        for p in factors:
            det = M[det][p[0]]
        if det != 1:
            continue
        key = tuple(factors)
        assert key not in sizes and gl4%cent==0
        sizes[key],eds[key] = gl4//cent,ty
        if any(len(f)==4 for f,part in ty):
            assert key not in H
            cubic += sizes[key]

    assert sum(sizes.values())==sl and H.keys()<=sizes.keys()
    assert cubic*(3*(q**3-1))==sl*(q**3-q)
    for key,n in H.items():
        assert degree*n % sizes[key]==0  # exact number of fixed structures
    missed = sizes.keys()-H.keys()
    D = sum(sizes[k] for k in missed)
    extra = sum(sizes[k] for k in F.keys()-L.keys())
    gap = 325*D-89*sl
    print(dict(q=q, degree=degree, SL=sl, class_sum=sum(sizes.values()),
               ambient_types=len(sizes), linear_types=len(L), normalizer_types=len(H),
               missed_types=len(missed), cubic_lower_bound=str(Fraction(cubic,sl)),
               extra_elements_fixed_via_Frobenius=extra,
               D=D, delta=str(Fraction(D,sl)), signed_test=gap), flush=True)
    if gap<0:
        print("Omitted (elementary divisors, GL-class size):",
              [(eds[k],sizes[k]) for k in sorted(missed)])

for q in (3,4,5):
    test(q)
```
