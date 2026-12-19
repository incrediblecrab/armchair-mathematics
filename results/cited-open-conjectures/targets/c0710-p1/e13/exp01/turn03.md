```python
from math import prod
from functools import lru_cache

def disk_check(S, center, K, y0, p, n):
    # X=K/(x+center), Y=y0*y/(x+center)^3.
    R = tuple(K//(center-i) for i in S if i != center)
    assert all(K % (center-i) == 0 for i in S if i != center)
    assert prod(-r for r in R) == y0*y0
    assert len({r % p for r in R}) == 5 and (2*y0*K) % p != 0
    m = p*p

    def norm(a):
        a = [z % m for z in a]
        while a and not a[-1]:
            a.pop()
        return tuple(a)
    def coef(a,i):
        return a[i] if i < len(a) else 0
    def add(a,b):
        return norm(coef(a,i)+coef(b,i) for i in range(max(len(a),len(b))))
    def scale(a,s):
        return norm(s*z for z in a)
    def sub(a,b):
        return add(a,scale(b,-1))
    def mul(a,b):
        c = [0]*(len(a)+len(b))
        for i,v in enumerate(a):
            for j,w in enumerate(b):
                c[i+j] += v*w
        return norm(c)
    def divrem(a,u):
        assert u[-1] == 1
        q = [0]*max(0,len(a)-len(u)+1)
        while len(a) >= len(u):
            i = len(a)-len(u)
            q[i] = a[-1]
            a = sub(a,(0,)*i+scale(u,a[-1]))
        return norm(q),a
    def rem(a,u):
        return divrem(a,u)[1]
    def exact(a,u):
        q,r = divrem(a,u)
        assert not r
        return q
    def inv(a,u):
        a = rem(a,u)
        b,c = coef(a,0),coef(a,1)
        if len(u)==2:
            return (pow(b,-1,m),) if b%p else None
        e,d,_ = u
        det = b*(b-c*d)+c*c*e
        if not det%p:
            return None
        return scale((b-c*d,-c),pow(det,-1,m))

    f = (1,)
    for r in R:
        f = mul(f,(-r,1))
    def reduce_divisor(u,v):
        assert not rem(sub(f,mul(v,v)),u)
        if len(u)<=3:
            return u,rem(v,u)
        # With degree four, perform reduction only in the chart in
        # which both residual points stay finite modulo p.
        if len(u)==5 and coef(v,3)%p==0:
            return None
        t = exact(sub(f,mul(v,v)),u)
        assert len(t)==3 and t[-1]%p
        u1 = scale(t,pow(t[-1],-1,m))
        return u1,rem(scale(v,-1),u1)

    def compose(A,B):
        u,v = A
        s,t = B
        if A==B:
            h = inv(scale(v,2),u)
            if h is None:
                return None
            b = rem(mul(h,exact(sub(f,mul(v,v)),u)),u)
        else:
            h = inv(u,s)
            if h is None:
                return None
            b = rem(mul(h,sub(t,v)),s)
        return reduce_divisor(mul(u,s),add(v,mul(u,b)))

    # eD for e<=3: interpolate the Taylor expansion of Y at (0,y0).
    c0 = y0%m
    c1 = f[1]*pow(2*c0,-1,m)%m
    c2 = (f[2]-c1*c1)*pow(2*c0,-1,m)%m
    base = {e:reduce_divisor((0,)*e+(1,),norm((c0,c1,c2)[:e])) for e in (1,2,3)}
    @lru_cache(None)
    def multiple(e):
        if e in base:
            return base[e]
        for j in range(e//2,max(0,e//2-24),-1):
            A,B = multiple(j),multiple(e-j)
            if A is not None and B is not None:
                out = compose(A,B)
                if out is not None:
                    return out
        return None

    print("S,p,n,R,marked ordinates mod p:",S,p,n,R,(y0%p,-y0%p))
    if p==13:
        print("3D,8D mod 169 (low coefficients first):",multiple(3),multiple(8))
    answers = []
    for c in range(3,18):
        A,B = multiple(c),multiple(n+c)
        if A is None or B is None:
            continue
        u,v = A
        U,V = B
        if len(u)!=3 or len(U)!=3 or (u[1]**2-4*u[0])%p==0:
            continue
        h = inv(scale(v,2),u)
        if h is None:
            continue
        assert all((coef(u,i)-coef(U,i))%p==0 and
                   (coef(v,i)-coef(V,i))%p==0 for i in range(3))
        du = tuple((U[i]-u[i])//p for i in (0,1))
        # If u has roots x_j, dx_j/p=-du(x_j)/u'(x_j). The sum of
        # H(x_j)/u'(x_j) is the linear coefficient of H modulo u.
        g = rem(scale(mul(du,h),-1),u)
        logvec = coef(g,1)%p,coef(rem(mul((0,1),g),u),1)%p
        if not answers:
            print("base multiple c; cD and (n+c)D mod p^2:",c,A,B)
        answers.append((c,logvec))
        if len(answers)==3:
            break
    assert len(answers)>=2 and len({v for c,v in answers})==1
    h0,h1 = answers[0][1]
    assert h1 != 0
    diff = (1,(-h0*pow(h1,-1,p))%p)
    print("independent base multiples and log(nD)/p:",answers)
    print("annihilator (1+bX)dX/(2Y), coefficients:",diff,
          "values in X-coordinate at both disks:",[pow(2*z,-1,p) for z in (y0,-y0)])

disk_check((0,1,8,11,19,23),11,-7920,31363200,13,22)
disk_check((33,39,48,54,55,56),54,-420,58800,59,3296)
```
