```python
from math import prod

def prime_divs(n):
    ps = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return ps + ([n] if n > 1 else [])

def phi(k):
    if k == 1:
        return [-1, 1]
    d = k
    terms = [(k, 1)]
    for p in prime_divs(k):
        d = d//p*(p-1)
        terms += [(j//p, -e) for j,e in terms]
    a = [1] + [0]*d
    for j,e in terms:
        if e == 1:
            for i in range(d,j-1,-1):
                a[i] -= a[i-j]
        else:
            for i in range(j,d+1):
                a[i] += a[i-j]
    return a

def ev(a,b,p=None):
    v = 0
    if p is None:
        for c in reversed(a):
            v = v*b+c
    else:
        for c in reversed(a):
            v = (v*b+c) % p
    return v

def quotient(a,b):
    w = a[:]
    n = len(b)-1
    q = [0]*(len(a)-n)
    for i in reversed(range(len(q))):
        q[i] = w[i+n]
        if q[i]:
            for j,c in enumerate(b):
                w[i+j] -= q[i]*c
    return None if any(w) else q

A = phi(715)
E = A[::2]
S = [a+b for a,b in zip(A,phi(1430),strict=True)]
assert S[::2] == [2*c for c in E] and not any(S[1::2])
print("deg E, sum coefficient at 14, height E:",len(E)-1,S[14],max(map(abs,E)),flush=True)

# phi(k)<=240 implies at most four distinct primes (1*2*4*6*10>240).
# Hence k/phi(k)<=2*(3/2)*(5/4)*(7/6)=35/8.
assert len(E)-1 == 240
B = 1050
v2 = [0]+[(1<<k)-1 for k in range(1,B+1)]
R = E[:]
removed = []
for k in range(1,B+1):
    for j in range(2*k,B+1,k):
        v2[j] //= v2[k]
    if ev(R,2) % v2[k]:
        continue
    f = phi(k)
    e = 0
    while len(R) >= len(f):
        Q = quotient(R,f)
        if Q is None:
            break
        R = Q
        e += 1
    if e:
        removed.append((k,e))
print("cyclotomic (index,multiplicity), residual degree:",removed,len(R)-1,flush=True)

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def gcddeg(a,b,p):
    while b:
        n = len(b)-1
        if n == 0:
            return 0
        inv = pow(b[-1],-1,p)
        for k in range(len(a)-1,n-1,-1):
            z = a[k]*inv % p
            if z:
                for i in range(n):
                    a[k-n+i] -= z*b[i]
        a,b = b,trim([v%p for v in a[:n]])
    return len(a)-1

def degrees(t,p):
    f = [c%p for c in t]
    n = len(f)-1
    if gcddeg(f[:],trim([i*f[i]%p for i in range(1,n+1)]),p):
        return None
    # Columns of Frobenius in F_p[X]/f, computed by monic reduction.
    v = [1]+[0]*(n-1)
    cols = [v]
    for i in range(1,n):
        for _ in range(p):
            z = v[-1]
            v = [(-z*f[0])%p]+[(u-z*c)%p for u,c in zip(v,f[1:-1])]
        cols.append(v)
    rows = list(zip(*cols))
    X = [0,1]+[0]*(n-2)
    v = X
    ds = []
    for j in range(1,n//2+1):
        v = [sum(u*c for u,c in zip(row,v))%p for row in rows]
        g = trim([(c-u)%p for c,u in zip(v,X)])
        m = gcddeg(f[:],g,p)-sum(k for k in ds if j%k == 0)
        assert m >= 0 and m%j == 0
        ds.extend([j]*(m//j))
        left = n-sum(ds)
        if left < 2*(j+1):
            if left:
                ds.append(left)
            break
    assert sum(ds) == n
    return ds

def experiment():
    if len(R) == 1:
        print("constant residual",R[0])
        return
    assert R == R[::-1] and len(R)%2 == 1
    h = len(R)//2
    T = [R[h]]+[0]*h
    prev,cur = [2],[0,1]
    for j in range(1,h+1):
        for i,c in enumerate(cur):
            T[i] += R[h+j]*c
        nxt = [0]+cur
        for i,c in enumerate(prev):
            nxt[i] -= c
        prev,cur = cur,nxt
    assert T[-1] == 1
    ps = [p for p in range(2,1500) if prime_divs(p)==[p]]
    mask = (1<<(h+1))-1
    for p in ps:
        if p > 101 or mask.bit_count()==2:
            break
        ds = degrees(T,p)
        if ds is None:
            continue
        bits = 1
        for d in ds:
            bits |= bits<<d
        if mask & bits != mask:
            mask &= bits
            print("T mod",p,"factor degrees",ds,flush=True)
    print("possible rational T factor degrees:",[i for i in range(h+1) if mask>>i&1],flush=True)

    def witness(a,q,disc):
        deriv = [i*a[i] for i in range(1,len(a))]
        for p in ps:
            if (p-1)%q:
                continue
            coeff = [c%p for c in a]
            for b in range(p):
                u = (b*b-4)%p if disc else b
                if not u or ev(coeff,b,p):
                    continue
                z = pow(u,(p-1)//q,p)
                slope = ev(deriv,b,p)
                if z!=1 and slope:
                    return (p,b,slope,u,z)
    print("T discriminant witness (p,b,derivative,u,power):",witness(T,2,True),flush=True)
    for D,q in [(1,2),(5,5),(11,11),(13,13)]:
        print("D,q =",D,q,"R nonpower witness (p,b,derivative,u,power):",
              witness(R,q,False),flush=True)

experiment()
```
