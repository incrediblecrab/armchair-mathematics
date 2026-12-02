```python
from math import comb, factorial, prod
from functools import cache
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def cols(r, lam):
    return tuple(i+h for i,h in enumerate(reversed(lam + (0,)*(r-len(lam)))))

def shapes(r, lo, hi):
    for A in range(1,r):
        for B in range(1,r-A+1):
            for p in range(2,(hi-B)//A+1):
                for q in range(max(1,(lo-A*p+B-1)//B),min(p-1,(hi-A*p)//B)+1):
                    yield (p,)*A + (q,)*B

def plans(Js,r):
    out = []
    level = Js
    for k in range(r,0,-1):
        cs = [[J[:j]+J[j+1:] for j in range(k)] for J in level]
        nxt = sorted({C for row in cs for C in row})
        ix = {C:i for i,C in enumerate(nxt)}
        out.append([[(ix[C], n if (k-1-j)%2==0 else -1-n)
                     for j,C in enumerate(row) for n in (k-1+J[j],)]
                    for J,row in zip(level,cs)])
        level = nxt
    return out[::-1]

def interpolate(a):
    a = list(a)
    newton = []
    for j in range(len(a)):
        c,rem = divmod(a[0],factorial(j))
        assert not rem
        newton.append(c)
        a = [y-x for x,y in zip(a,a[1:])]
    p = [newton[-1]]
    for j in range(len(newton)-2,-1,-1):
        p = [newton[j]-j*p[0]] + [x-j*y for x,y in zip(p,p[1:])] + [p[-1]]
    return p

def moments(N,x,b):
    return [1]+[x*prod(x+h+(n-h)*b for h in range(1,n)) for n in range(1,N+1)]

def bareiss(a):
    a = [row[:] for row in a]
    prev = sign = 1
    for j in range(len(a)-1):
        i = next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:
            return 0
        if i != j:
            a[i],a[j] = a[j],a[i]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1,len(a)):
            for h in range(j+1,len(a)):
                a[i][h],rem = divmod(pivot*a[i][h]-a[i][j]*a[j][h],prev)
                assert not rem
        prev = pivot
    return sign*a[-1][-1]

def independent(r,J,k,j):
    S = r*(r-1)//2+sum(J)
    N = r-1+J[-1]
    w = (factorial(r)*(N+1)**S).bit_length()+1
    B = Z(1)<<w
    vals = []
    for x in range(S+1):
        m = moments(N,x,B)
        vals.append(bareiss([[m[i+h] for h in J] for i in range(r)]))
    z = interpolate(vals)[k]
    for _ in range(j+1):
        c = ((z+B//2) % B)-B//2
        z = (z-c)>>w
    return int(c)

@cache
def weights(d):
    return [[comb(d-2*h,j-h) for h in range(j+1)] for j in range(d//2+1)]

def scan(r,lo,hi):
    start = monotonic()
    Js = sorted(cols(r,lam) for lam in shapes(r,lo,hi))
    assert len(set(Js)) == len(Js)
    D = r*(r-1)//2
    M = D+max(map(sum,Js))
    N = r-1+max(J[-1] for J in Js)
    w = (factorial(r)*(N+1)**M).bit_length()+1
    B = Z(1)<<w
    factors = [[]]+[[h*(n-h)+(n-2*h)**2*B for h in range(1,(n+1)//2)]
                    for n in range(1,N+1)]
    ops = plans(Js,r)
    grid = []
    # Remove x from rows 1,...,r-1. The shape-defect bound d>=D
    # gives x-degree <= sum(J)-(r-1) for the remaining determinant.
    for x in range(max(map(sum,Js))-r+2):
        m = [1]+[(x+n//2 if n%2==0 else 1)*prod(x*(x+n)+c for c in factors[n])
                 for n in range(1,N+1)]
        m0 = [1]+[x*z for z in m[1:]]
        signed = m+[-z for z in reversed(m)]
        signed0 = m0+[-z for z in reversed(m0)]
        vals = [signed0[row[0][1]] for row in ops[0]]
        for plan in ops[1:]:
            vals = [sum(vals[i]*signed[n] for i,n in row) for row in plan]
        grid.append(vals)

    check = moments(N,2,3)
    pow3 = [3**j for j in range(M+1)]
    pos = zero = interior = exceptions = 0
    sampleJ = cols(r,(19,13))
    mask = int(B)-1
    halfbase = int(B)//2
    for J,vs in zip(Js,zip(*grid)):
        S = D+sum(J)
        total = count = 0
        for ell,z in enumerate(interpolate(vs[:sum(J)-r+2])):
            k = r-1+ell
            d = S-k
            z = int(z)
            gamma = []
            for h in range(d//2+1):
                c = ((z+halfbase)&mask)-halfbase
                gamma.append(c)
                z = (z-c)>>w
            assert not z
            half = [sum(c*f for c,f in zip(gamma,row)) for row in weights(d)]
            layer = half + (half[-2::-1] if d%2==0 else half[::-1])
            for j,c in enumerate(half):
                if c<0:
                    assert independent(r,J,k,j)==c
                    print("CONFIRMED NEGATIVE",r,J,(k,d-j,j),c,flush=True)
                    return False
            npos = sum(c>0 for c in layer)
            count += npos
            interior += sum(c>0 for c in layer[3:-3])
            dense = k >= r-int(J[0]==0)
            exceptions += len(layer)-npos if dense else npos
            total += (1<<k)*sum(c*f for c,f in zip(layer,pow3))
            if r==7 and J==sampleJ and k==(sum(J)+r-1)//2:
                p = d//2
                assert independent(r,J,k,p)==half[-1]
                print("Independent interior coefficient:",r,J,(k,d-p,p),half[-1],flush=True)
        assert total == bareiss([[check[i+h] for h in J] for i in range(r)])
        pos += count
        zero += comb(S+2,2)-count
    print("r",r,"weights",(lo,hi),"minors",len(Js),"positive",pos,"zero",zero,
          "positive_with_a,b>=3",interior,"support_exceptions",exceptions,
          "seconds",round(monotonic()-start,2),flush=True)
    return True

def run():
    for r in range(3,8):
        for lo in range(21 if r==7 else 25,33,4):
            if not scan(r,lo,lo+3):
                return
    for r in range(3,8):
        p = [1]+[0]*12
        for j in range(1,r+1):
            for n in range(j,13):
                p[n] += p[n-j]
        pairs = sum(p[i]*p[j] for i in range(13) for j in range(13-i))
        print("r",r,"LR-covered ordered (I,J) pairs with combined partition weight <=12:",pairs)
run()
```
