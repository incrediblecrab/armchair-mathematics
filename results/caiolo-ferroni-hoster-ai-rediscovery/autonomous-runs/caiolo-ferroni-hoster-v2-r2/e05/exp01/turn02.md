```python
from functools import cache
from math import comb, factorial
from time import monotonic

N = 128
bits = (factorial(N) << (N+8)).bit_length()
radix = 1 << bits
mask = radix-1
start = monotonic()

def c(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def sg(g):
    return 1 if g & 1 else -1

def geomnum(v, j):
    return (v << (bits*j)) - v

def quotient(a):
    b, rem = divmod(a, mask)
    assert rem == 0
    return b

# Exact Kronecker evaluation in x, not the gamma-basis recursion of turn 1.
@cache
def B(r):
    if not r:
        return 1
    return quotient(sum(sg(r-i)*comb(r,i)*geomnum(B(i),r-i+1)
                        for i in range(r)))

@cache
def D(f,q):
    r = f+q-1
    a = 0
    for m in range(r):
        count = comb(f+q,m)-q*c(f,m-q+1)-c(f,m-q)
        a += sg(r-m)*count*geomnum(B(m),r-m+1)
    for i in range(f):
        a += sg(f-i)*comb(f,i)*geomnum(D(i,q),f-i+1)
    return quotient(a)

def unpack_gamma(a, degree):
    p = []
    for i in range(degree+1):
        v = a & mask
        if v >= radix//2:
            v -= radix
        p.append(v)
        a = (a-v) >> bits
    assert a == 0 and p == p[::-1]
    d = degree//2
    g = []
    for i in range(d+1):
        gi = p[i]
        g.append(gi)
        for j in range(i+1,d+1):
            p[j] -= gi*c(degree-2*i,j-i)
    return tuple(g)

def affine(n):
    w = n-4
    sp = {k:sg(k-3)*geomnum(B(n-k),k-3) for k in range(4,n+1)}
    base = unpack_gamma(quotient(sum(comb(n,k)*v for k,v in sp.items())),w)
    delta = [(0,)*len(base)]*(n-1)
    for s in range(3,n-1):
        q = n-s
        a = -sum((c(s,k)+q*c(s,k-1))*sp[k] for k in range(4,s+2))
        a += sum(comb(s,k)*sg(k-2)*geomnum(D(s-k,q),k-2)
                 for k in range(3,s+1))
        delta[s] = unpack_gamma(quotient(a),w)
        assert delta[s][0] == -comb(s,3)
    assert base[0] == comb(n-1,3)
    return base,delta

def direct(n, blocks):
    E = (1<<n)-1
    lines = [sum(1<<j for j in b) for b in blocks]
    def rN(s):
        return min(2,s.bit_count()) if s.bit_count()<=2 or any(s&b==s for b in lines) else 3
    r = [z.bit_count()+rN(E^z)-3 for z in range(E+1)]
    flats = [z for z in range(E+1)
             if all(r[z|1<<j]>r[z] for j in range(n) if not (z>>j)&1)]
    mu = {}
    H = {0:[1]}
    for t in flats:
        if not t:
            mu[0,0]=1
            continue
        h = [0]*r[t]
        for s in flats:
            if s>=t:
                break
            if s&t != s:
                continue
            g = r[t]-r[s]
            k = [0]*(g+1)
            for w in flats:
                if w>=t:
                    break
                if s&w==s and w&t==w:
                    k[r[w]-r[s]] += mu[s,w]
            mu[s,t] = k[g] = -sum(k)
            # K=(-1)^g chi^rev; synthetic division by x-1.
            acc = 0
            bar = [0]*g
            for j in range(g,0,-1):
                acc += (-1)**g*k[j]
                bar[j-1] = acc
            assert -acc == (-1)**g*k[0]
            for i,ai in enumerate(H[s]):
                for j,bj in enumerate(bar):
                    h[i+j] += ai*bj
        mu[t,t] = 1
        H[t] = h
    return len(flats),tuple(H[E])

blocks8 = [(0,1,2,3),(0,4,5,6),(1,4,7),(2,6,7)]
nf, hh = direct(8, blocks8)
assert hh == (25,457,1057,457,25)
print("independent Definition 3.1 inversion:", nf, "flats, H ascending", hh, flush=True)

def vertices(n):
    yield (1,0,0,0,0,0)
    for l in range(3,n-1):
        P,A = comb(n,2)-comb(l,2),comb(n-l,2)
        yield 1,l,0,0,0,0
        J = [(j,comb(j,2),comb(j-1,2)) for j in range(3,min(l,n-l+1)+1)]
        for j,p,a in J:
            if P*a<=A*p:
                yield p,l,j,P,0,0
            else:
                yield a,l,j,A,0,0
            if A*p<=P*a:
                continue
            for k,b,e in J:
                x,y = P*e-A*b,A*p-P*a
                if k>j and x>0:
                    yield p*e-a*b,l,j,x,k,y

def uv(i,bitsgrid):
    e,j = divmod(i,1<<bitsgrid)
    m = (1<<bitsgrid)+j
    e -= bitsgrid
    return (m<<e,0) if e>=0 else (m,-e)

def value(p,u,q):
    # 2^(qd) G(-u/2^q).
    a = p[-1]
    k = q
    for b in p[-2::-1]:
        a = (b<<k) - u*a
        k += q
    return a

def brackets(base,n):
    d = len(base)-1
    for bitsgrid in (4,5,6,7):
        grid = 1<<bitsgrid
        jumps=[]
        sign=1
        for i in range((-n-4)*grid,(2*n.bit_length()+4)*grid):
            v = value(base,*uv(i,bitsgrid))
            if v*sign<0:
                jumps.append(i)
                sign = -sign
                if len(jumps)==d:
                    return bitsgrid,jumps
    raise ArithmeticError(("uniform grid",n,len(jumps),d))

def certify(n,base,delta):
    vs = list(vertices(n))
    d = len(base)-1
    g,jumps = brackets(base,n)
    def test(b,a,sign):
        if sign*b<=0:
            return False
        return all(sign*(den*(b+a[l])+h*a[j]+i*a[k])>0 for den,l,j,h,k,i in vs)
    assert test(base[0],[p[0] for p in delta],1)
    assert test(base[-1],[p[-1] for p in delta],1)
    points=[]
    for ix,(low,up) in enumerate(zip(jumps,jumps[1:]),1):
        sign = (-1)**ix
        mid = (low+up-1)//2
        order = [mid, (low+mid)//2, (mid+up-1)//2]
        order += list(range(low,up))
        for i in dict.fromkeys(order):
            u,q = uv(i,g)
            if test(value(base,u,q),[value(p,u,q) for p in delta],sign):
                while q and u%2==0:
                    u//=2
                    q-=1
                points.append((u,q))
                break
        else:
            return len(vs),points,ix
    return len(vs),points,None

totalvertices = totalroots = totaldegrees = good = 0
misses = []
for n in range(8,N+1):
    base,delta=affine(n)
    if n==8:
        assert tuple(base[i]+2*delta[3][i]+2*delta[4][i] for i in range(3))==(25,357,193)
    if n==40:
        assert tuple(base[i]+delta[20][i]+delta[21][i] for i in (0,1,18)) == (
            6669,824911119197436,2015172818955507536985357269312247344613)
    nv,pts,miss=certify(n,base,delta)
    if miss is not None:
        misses.append((n,miss))
        print("NO GLOBAL CERTIFICATE",n,"at gamma interval",miss,flush=True)
    else:
        good += 1
        totalvertices += nv
        totaldegrees += len(base)-1
        totalroots += nv*(len(base)-1)
    if n%8==0 or n==N:
        print("n",n,"good",good,"cumulative vertices",totalvertices,
              "sum degrees",totaldegrees,"vertex-root intervals",totalroots,
              "seconds",round(monotonic()-start,1),flush=True)
    if n in (16,64,128) and miss is None:
        print("n",n,"interval separator magnitudes as (u,q) = u/2^q:",pts,flush=True)
print("FINAL",good,totalvertices,totaldegrees,totalroots,"misses",misses,flush=True)
```
