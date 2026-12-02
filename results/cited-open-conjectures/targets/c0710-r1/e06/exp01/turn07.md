```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from random import Random
from sympy import factorint, primerange

targets = [(0,1,6,17,18,27), (0,1,7,14,25,27),
           (0,1,12,16,21,25), (0,2,4,21,25,27)]

# Compute an annihilating differential modulo p from a nonzero formal
# logarithm modulo p². Work in a smooth translated degree-two Mumford
# chart: subtracting the coordinates of T from those of T+nP gives
# the first-order Abel-Jacobi logarithm, not just a group-order test.
def direction(e,x0,y0,p):
    M = p*p
    def trim(a):
        a = [z%M for z in a]
        while a and not a[-1]: a.pop()
        return a
    def plus(a,b,sg=1):
        c = list(a)+[0]*max(0,len(b)-len(a))
        for i,z in enumerate(b): c[i] += sg*z
        return trim(c)
    def mul(a,b):
        if not a or not b: return []
        c = [0]*(len(a)+len(b)-1)
        for i,z in enumerate(a):
            for j,w in enumerate(b): c[i+j] += z*w
        return trim(c)
    def div(a,b):
        assert b and b[-1]==1
        a = list(a)
        q = [0]*max(0,len(a)-len(b)+1)
        for i in reversed(range(len(q))):
            z = q[i] = a[i+len(b)-1]
            for j,w in enumerate(b): a[i+j] = (a[i+j]-z*w)%M
        return trim(q),trim(a)
    def exact(a,b):
        q,r = div(a,b)
        assert not r
        return q
    def rem(a,b): return div(a,b)[1]
    def inv(a,u):
        a = rem(a,u)+[0,0]
        if len(u)==2:
            s = a[0]
            return None if s%p==0 else [pow(s,-1,M)]
        c,b,_ = u
        s,t = a[:2]
        norm = (s*(s-b*t)+c*t*t)%M
        if norm%p==0: return None
        return trim([z*pow(norm,-1,M) for z in (s-b*t,-t)])
    f = [1]
    for r in e: f = mul(f,[-r,1])
    def reduce(u,v):
        if len(u)<=3: return u,rem(v,u)
        a = exact(plus(f,mul(v,v),-1),u)
        if len(a)!=3 or a[-1]%p==0: return None
        a = trim([z*pow(a[-1],-1,M) for z in a])
        return a,rem([-z for z in v],a)
    def double(D):
        u,v = D
        iv = inv(mul([2],v),u)
        if iv is None: return None
        k = rem(mul(exact(plus(f,mul(v,v),-1),u),iv),u)
        return reduce(mul(u,u),plus(v,mul(u,k)))
    def join(D,E):
        u,v = D
        h,w = E
        iv = inv(u,h)
        if iv is None: return None
        k = rem(mul(plus(w,v,-1),iv),h)
        return reduce(mul(u,h),plus(v,mul(u,k)))
    def ev(a,x): return sum(z*pow(x,i,M) for i,z in enumerate(a))%M
    def md(q): return q.numerator*pow(q.denominator,-1,M)%M
    X,Y = md(x0),md(y0)
    assert Y*Y%M==ev(f,X)
    if Y%p==0: return None
    chi = [0]+[-1]*(p-1)
    for i in range(1,p): chi[i*i%p]=1
    d = chi.index(-1)
    N1 = p+1+sum(chi[ev(f,x)%p] for x in range(p))
    N2 = p*p+1+sum(chi[prod((a-r)**2-d*b*b for r in e)%p]
                    for a in range(p) for b in range(p))
    n = (N1*N1+N2)//2-p  # #J(F_p) via Sym²(C)
    jumps = {1:([(-X)%M,1],trim([Y]))}
    k = 1
    while 2*k<=n:
        V = double(jumps[k])
        if V is None: break
        k *= 2
        jumps[k]=V
    for a,b in ((1,4),(1,8),(2,8),(4,16)):
        if a in jumps and b in jumps:
            V = join(jumps[a],jumps[b])
            if V is not None: jumps[a+b]=V
    steps = sorted(jumps,reverse=True)
    pts = []
    for x in range(p):
        for y in range(1,p):
            if (y*y-ev(f,x))%p==0:
                v = (y+p*((ev(f,x)-y*y)//p)*pow(2*y,-1,p))%M
                assert v*v%M==ev(f,x)
                pts.append((x,v))
    rng = Random(p+e[-1])
    for trial in range(35):
        if len({x for x,y in pts})<2: return None
        (a,s),(b,t) = rng.sample(pts,2)
        if a==b: continue
        m = (t-s)*pow(b-a,-1,M)%M
        T = mul([-a,1],[-b,1]),trim([s-m*a,m])
        # Every successful join is exact modulo p². Retry another chart
        # if the chosen chain encounters a nonunit interpolation pivot.
        D,j = T,0
        while j<n:
            for k in steps:
                if k<=n-j:
                    U = join(D,jumps[k])
                    if U is not None: break
            else: break
            D,j = U,j+k
        if j!=n: continue
        assert all(z%p==0 for z in plus(D[0],T[0],-1))
        assert all(z%p==0 for z in plus(D[1],T[1],-1))
        du = plus(D[0],T[0],-1)
        dx1 = -(ev(du,a)//p)*pow(a-b,-1,p)%p
        dx2 = -(ev(du,b)//p)*pow(b-a,-1,p)%p
        l1,l2 = dx1*pow(2*s,-1,p)%p,dx2*pow(2*t,-1,p)%p
        L,H = (l1+l2)%p,(a*l1+b*l2)%p
        if not (L or H): return None
        # (H-L*x)dx/(2y) modulo p; L=0 gives a double zero at infinity.
        zero = H*pow(L,-1,p)%p if L else None
        return n,(a,s,b,t),(L,H),zero
    return None

def global_class(e,x,S):
    if x is None: return 0
    a = [F(x-r) for r in e]
    if 0 in a: a[a.index(0)] = prod(t for t in a if t)
    out = 0
    for j,x in enumerate(a[:4]):
        n = x.numerator*x.denominator
        m,n = int(n<0),abs(n)
        for k,p in enumerate(S,1):
            while n%p==0:
                n//=p
                m ^= 1<<k
        assert isqrt(n)**2==n
        out |= m<<(j*(1+len(S)))
    return out

for I in targets:
    K = prod(I[1:])
    roots = sorted(-K//i for i in I[1:])
    r = roots[0]
    h = prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*(z-r for z in roots))).items())
    e = tuple((z-r)//(h*h) for z in roots)
    x0,y0 = F(-r,h*h),F(K*K,h**5)
    assert prod(x0-z for z in e)==y0*y0
    S = sorted({2}.union(*(factorint(v-u) for u,v in combinations(e,2))))
    G = [-1]+S
    known = {None,*map(F,e),x0}
    classes = {0}
    for x in known:
        v = global_class(e,x,S)
        classes |= {c^v for c in classes}
    assert len(classes)==32  # saturates the preceding rank <=1 certificate
    primes = [p for p in primerange(5,252) if p not in S and (y0.numerator*y0.denominator)%p]
    fibers,empty = {},{}
    for p in primes:
        squares = {i*i%p for i in range(p)}
        ch = lambda z: int(z%p not in squares)
        coeff = sum(ch(g)<<i for i,g in enumerate(G))
        def red(c):
            return sum((((c>>(j*len(G)))&coeff).bit_count()%2)<<j for j in range(4))
        disks = {0:{None}}
        for x in range(p):
            a = [(x-z)%p for z in e]
            if prod(a)%p not in squares: continue
            if 0 in a: a[a.index(0)]=prod(t for t in a if t)%p
            disks.setdefault(sum(ch(z)<<j for j,z in enumerate(a[:4])),set()).add(x)
        knownp = {None if x is None else x.numerator*pow(x.denominator,-1,p)%p for x in known}
        for c in classes:
            xs = disks.get(red(c),set())
            if not xs: empty.setdefault(c,p)
            elif xs<=knownp: fibers[p,c]=xs
    remaining = classes-empty.keys()
    print("\nI",I,"cosets excluded by empty fiber",len(empty),"remaining",len(remaining))
    used = set()
    while remaining:
        opts = [(sum((p,c) in fibers for c in remaining),-p) for p in primes if p not in used]
        if not opts or max(opts)[0]==0: break
        _,mp = max(opts)
        p = -mp
        used.add(p)
        cert = direction(e,x0,y0,p)
        if cert is None: continue
        n,T,log,zero = cert
        solved = {c for c in remaining if (p,c) in fibers and zero not in fibers[p,c]}
        if solved:
            print("  p",p,"#J",n,"lifted T=(x1,y1,x2,y2)",T,
                  "log(nP)/p",log,"zero x",zero,"cosets certified",len(solved))
            remaining -= solved
    print("unresolved global classes",sorted(remaining))
    if not remaining:
        print("COMPLETE: original sextic has its two infinities and only finite slopes",
              sorted(-i for i in I),"; every finite slope is a branch.")
```
