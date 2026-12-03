```python
from math import prod
from functools import lru_cache

# The 59-disk certificate alone does not eliminate the second mask.
# Test whether the SAME rank-one curve gives an unconditional obstruction
# at a different good prime forced by its six indices alone.
S = (33,39,48,54,55,56)
R = (-20,-28,-70,420,210)
y0 = 58800
assert all((-420) == r*(54-i) for r,i in zip(R,(33,39,48,55,56)))
assert prod(-r for r in R) == y0*y0

def translates(I,p):
    qr = {j*j%p for j in range(p)}
    return [[t for t in range(p) if all((t+i)%p in C for i in I)]
            for C in (qr,{0}|(set(range(p))-qr))]

def jac_order(p):
    chi = [0 if not x else 1 if pow(x,(p-1)//2,p)==1 else -1 for x in range(p)]
    h = chi.index(-1)
    n1 = p+1+sum(chi[prod(a-r for r in R)%p] for a in range(p))
    # Over F_p(sqrt(h)), the quadratic character is chi of the norm.
    n2 = p*p+1+sum(chi[prod((a-r)**2-h*b*b for r in R)%p]
                    for a in range(p) for b in range(p))
    assert (n1*n1+n2)%2 == 0
    return n1,n2,(n1*n1+n2)//2-p

def check(p):
    m = p*p
    def norm(a):
        a = [z%m for z in a]
        while a and not a[-1]:
            a.pop()
        return tuple(a)
    def cf(a,j):
        return a[j] if j<len(a) else 0
    def add(a,b):
        return norm(cf(a,j)+cf(b,j) for j in range(max(len(a),len(b))))
    def sc(a,z):
        return norm(x*z for x in a)
    def sub(a,b):
        return add(a,sc(b,-1))
    def mul(a,b):
        c = [0]*(len(a)+len(b))
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        return norm(c)
    def divrem(a,u):
        assert u[-1]==1
        q = [0]*max(0,len(a)-len(u)+1)
        while len(a)>=len(u):
            i = len(a)-len(u)
            q[i] = a[-1]
            a = sub(a,(0,)*i+sc(u,a[-1]))
        return norm(q),a
    def rem(a,u):
        return divrem(a,u)[1]
    def ex(a,u):
        q,r = divrem(a,u)
        assert not r
        return q
    def inv(a,u):
        a = rem(a,u)
        b,c = cf(a,0),cf(a,1)
        if len(u)==2:
            return (pow(b,-1,m),) if b%p else None
        e,d,_ = u
        det = b*(b-c*d)+e*c*c
        return sc((b-c*d,-c),pow(det,-1,m)) if det%p else None
    f = (1,)
    for r in R:
        f = mul(f,(-r,1))
    def red(u,v):
        assert not rem(sub(f,mul(v,v)),u)
        if len(u)<=3:
            return u,rem(v,u)
        if len(u)==5 and cf(v,3)%p==0:
            return None
        t = ex(sub(f,mul(v,v)),u)
        assert len(t)==3 and t[-1]%p
        z = sc(t,pow(t[-1],-1,m))
        return z,rem(sc(v,-1),z)
    def compose(A,B):
        u,v = A
        s,t = B
        if A==B:
            h = inv(sc(v,2),u)
            if h is None:
                return None
            b = rem(mul(h,ex(sub(f,mul(v,v)),u)),u)
        else:
            h = inv(u,s)
            if h is None:
                return None
            b = rem(mul(h,sub(t,v)),s)
        return red(mul(u,s),add(v,mul(u,b)))
    c0 = y0%m
    c1 = f[1]*pow(2*c0,-1,m)%m
    c2 = (f[2]-c1*c1)*pow(2*c0,-1,m)%m
    @lru_cache(None)
    def mult(e):
        if e<=3:
            return red((0,)*e+(1,),norm((c0,c1,c2)[:e]))
        for j in range(e//2,max(0,e//2-24),-1):
            A,B = mult(j),mult(e-j)
            if A is not None and B is not None:
                C = compose(A,B)
                if C is not None:
                    return C
        return None

    n1,n2,n = jac_order(p)
    ans = []
    for c in range(3,30):
        A,B = mult(c),mult(n+c)
        if A is None or B is None:
            continue
        u,v = A
        U,V = B
        if len(u)!=3 or len(U)!=3 or (u[1]**2-4*u[0])%p==0:
            continue
        h = inv(sc(v,2),u)
        if h is None:
            continue
        assert all((cf(u,j)-cf(U,j))%p==0 and (cf(v,j)-cf(V,j))%p==0 for j in range(3))
        du = tuple((U[j]-u[j])//p for j in (0,1))
        g = rem(sc(mul(du,h),-1),u)
        vec = cf(g,1)%p,cf(rem(mul((0,1),g),u),1)%p
        ans.append((c,A,B,vec))
        if len(ans)==2:
            break
    if not ans:
        print("No transverse chart found at",p)
        return False
    assert len({a[-1] for a in ans})==1
    v0,v1 = ans[0][-1]
    print("p, #C(Fp), #C(Fp^2), #J(Fp):",p,n1,n2,n)
    print("c, cD, (c+#J)D, log(#J D)/p:",ans)
    if not v1:
        return False
    print("normalized annihilator coefficients:",(1,-v0*pow(v1,-1,p)%p),
          "marked-disk coefficients:",[pow(2*y,-1,p) for y in (y0,-y0)])
    return True

for p in (13,19,37,43,61,83):
    assert len({r%p for r in R})==5 and (2*y0*420)%p
    assert translates(S,p)==[[],[]]
    if check(p):
        print("unconditional sextet exclusion at",p,
              "prefix translate counts:",[list(map(len,translates(S[:j],p))) for j in range(1,7)])
        break
else:
    print("No unconditional certificate obtained in the tested good primes.")
```
