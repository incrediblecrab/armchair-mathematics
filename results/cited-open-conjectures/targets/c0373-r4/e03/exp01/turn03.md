```python
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import comb, isqrt
from operator import mul
from time import monotonic
import mpmath as mp

# Cover intervals between the certified points, not just a finer grid.
getcontext().prec = 200
iv = mp.iv
iv.dps = 235
B, S, E = 1 << 720, 10**188, 10**645
N, K, J = 160, 80, 32
one, zero = (B,B), (0,0)

def ceil(x): return -((-x.numerator)//x.denominator)
def up(x,d): return F(ceil(x*d),d)
def dec(x): return D(x.numerator)/D(x.denominator)
def box(l,r): return (l*B).__floor__(), ceil(r*B)
def add(a,b): return a[0]+b[0], a[1]+b[1]
def sub(a,b): return a[0]-b[1], a[1]-b[0]
def scale(a,i): return a[0]*i, a[1]*i
def div(a,i): return a[0]//i, -((-a[1])//i)
def prod(a,b):
    v = a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]
    return min(v)//B, -((-max(v))//B)
def dot(a,b):
    l = r = 0
    for x,y in zip(a,b):
        v = x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1]
        l += min(v)
        r += max(v)
    return l//B, -((-r)//B)
def quotient(a,b):
    assert b[0][0] > 0
    inv = B*B//b[0][1], -((-B*B)//b[0][0])
    c = []
    for i,t in enumerate(a):
        c.append(prod(sub(t,dot(b[1:i+1],c[::-1])),inv))
    return c
def norm(a):
    return F(sum(max(-l,r) for l,r in a), B)

def boundary():
    z = iv.mpf(1024)/3
    pref = iv.exp(-z)/(2*iv.sqrt(iv.pi)*iv.sqrt(8))
    a = b = t = iv.mpf(1)
    for k in range(1,231):
        t = -t*((6*k-5)*(6*k-1))/(72*k*z)
        v = -t*(6*k+1)/(6*k-1)
        if k == 230:
            a += iv.mpf([-1,1])*abs(t)
            b += iv.mpf([-1,1])*abs(v)
        else:
            a += t
            b += v
    out = []
    for val in (pref*a,-8*pref*b):
        l,r = (F((-1)**sg*m)*F(2)**e for sg,m,e,_ in val._mpi_)
        assert max(abs(l),abs(r)) < F(1,10**147)
        mid = dec((l+r)/2)
        out.extend((mid,max(abs(F(mid)-l),abs(F(mid)-r))+F(1,10**435)))
    return out

def conv(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,t in enumerate(a):
        for j,v in enumerate(b):
            c[i+j] += t*v
    return c
def step(x4,q,eq,p,ep):
    x = D(x4)/4
    a,b = [D(1),-p/(4*q)],[]
    v = 2*q*q
    for i in range(480):
        b.append(sum(map(mul,a[:i+1],a[i::-1])))
        a.append((x*a[i]-(a[i-1]/4 if i else 0)+v*sum(map(mul,a[:i+1],reversed(b))))
                 /(16*(i+1)*(i+2)))
        if i >= 16 and max(map(abs,a[-8:])) < D("1e-177"):
            break
    else:
        raise ArithmeticError(("step degree",x4))
    A = [int(t.scaleb(188).to_integral_value()) for t in a]
    C = conv(conv(A,A),A)
    qf,pf = F(q),F(p)
    n,d = qf.as_integer_ratio()
    coef = d*d*S*S
    pad = A+[0]*(len(C)+3-len(A))
    residual = sum(abs(coef*(64*(i+2)*(i+1)*pad[i+2]-x4*pad[i]
                             +(pad[i-1] if i else 0))-8*n*n*t)
                   for i,t in enumerate(C))
    eta = abs(qf)*F(residual,4*coef*S)
    amp = abs(qf)*F(sum(map(abs,A)),S)
    w = isqrt(ceil(F(max(abs(x4),abs(x4-1)),4)+6*(amp+1)**2))+1
    e0 = max(eq,(ep+abs(pf+4*qf*F(A[1],S)))/w)
    e = up(F(1024,1024-w)**256,10**8)*(e0+eta/(4*w))
    assert e < 1
    qe,pe = qf*F(sum(A),S), -4*qf*F(sum(i*t for i,t in enumerate(A)),S)
    qn,pn = dec(qe),dec(pe)
    return qn,up(e+abs(F(qn)-qe),E),pn,up(w*e+abs(F(pn)-pe),E)

def model(x4,q,eq,p,ep):
    # t=2(s-x), Q(t)=q(x+t/2)/q(x), U(t)=R(x+t/2)/q(x)^2.
    x = F(x4,4)
    ql,qr = F(q)-eq,F(q)+eq
    assert ql > 0
    ys = [v/u for v in (F(p)-ep,F(p)+ep) for u in (ql,qr)]
    y,q2,xx = box(min(ys),max(ys)),box(ql**2,qr**2),box(x,x)
    a,b = [one,div(y,2)],[]
    for i in range(N+2):
        b.append(dot(a[:i+1],a[i::-1]))
        if i < N:
            v = add(prod(xx,a[i]),prod(scale(q2,2),dot(a[:i+1],b[::-1])))
            a.append(div(add(v,div(a[i-1],2)) if i else v,4*(i+1)*(i+2)))
    u = [sub(sub(prod(y,y),xx),q2)] + [div((-r,-l),2*(i+1)) for i,(l,r) in enumerate(b[:-1])]
    w = quotient(b,u)
    c = [add(prod(q2,b[i]),scale(w[i+1],2*(i+1))) for i in range(N+1)]

    # Bound the true analytic functions on the complex unit t-disk
    # in the l1 norm of their Taylor coefficients. For Q, fix its
    # first K+1 coefficients and contract on the remaining tail.
    Q = norm(a[:K+1])
    qsq = qr**2
    eps = F(1,10**12)
    tau = abs(x)+F(1,2)
    res = (tau*norm(a[K-2:K+1])+6*qsq*Q**2*norm(a[(K+1)//3:K+1]))/(4*K*(K+1))
    lip = (tau+6*qsq*(Q+eps)**2)/(4*K*(K+1))
    assert res+lip*eps < eps, ("Q contraction",x,float(res),float(lip))
    Q += eps
    Qt = norm(a[K//2:K+1])+eps
    # U_t=-Q^2/2; bound the part of U of degree > K.
    Ut = Q*Qt/(K+1)
    V = quotient([one]+[zero]*K,u[:K+1])
    un,vn = norm(u[:K+1]),norm(V)
    # U*V-1 vanishes through degree K; bound its remaining norm.
    defect = Ut*vn+norm(u[K//2:K+1])*vn+un*norm(V[K//2:])
    assert defect < F(1,2), ("U inverse",x,float(defect))
    I = 2*vn
    Qs = max(map(abs,ys))/1 + (tau*Q+2*qsq*Q**3)/2
    # c0=q(x)^2 Q^2+2QQ_s/U+(Q^2/U)^2. Cauchy's bound is M
    # for every Taylor coefficient, including those beyond degree N.
    M = ceil(qsq*Q**2+2*Q*Qs*I+Q**4*I**2)
    c = [(max(l,-M*B),min(r,M*B)) for l,r in c]
    assert all(l<=r for l,r in c)
    return c,M

choose = [[comb(n,i) for n in range(i,N+1)] for i in range(2*J+1)]
def cell(c,M,lo,hi,den):
    # Enclose the first 65 Taylor coefficients at EVERY real center
    # t in [lo/den,hi/den], using the binomial translation identity.
    assert 4*max(abs(lo),abs(hi)) <= den
    d = []
    for i,cs in enumerate(choose):
        a,b = 0,0
        for n in range(N,i-1,-1):
            v = a*lo,a*hi,b*lo,b*hi
            weight = cs[n-i]
            a = min(v)//den + weight*c[n][0]
            b = -((-max(v))//den) + weight*c[n][1]
        # Ratio of successive omitted absolute majorants is < 1/2.
        assert N+2 < 2*(N+2-i)
        e = -((-2*M*B*comb(N+1,i))//(4**(N+1-i)))
        d.append((a-e,b+e))
    out = []
    for j in range(J+1):
        out.append(d[0])
        if d[0][0] <= 0 or j == J:
            break
        g = quotient([scale(t,i) for i,t in enumerate(d) if i],d)
        # d_j=c_j/2^j; conversion of two t-derivatives costs 4.
        d = [sub(d[i],div(scale(g[i+1],4*(i+1)),1<<(j+1))) for i in range(len(g)-1)]
    return out

t0 = monotonic()
q,eq,p,ep = boundary()
mins = [None]*(J+1)
fail = []
leaves = boxes = 0
for x4 in range(256,-81,-1):
    if x4 <= 160:
        c,M = model(x4,q,eq,p,ep)
        todo = [(0 if x4==-80 else -1,0 if x4==160 else 1,4,0)]
        while todo:
            lo,hi,den,depth = todo.pop()
            out = cell(c,M,lo,hi,den)
            boxes += 1
            if out[-1][0] <= 0 and depth < 2:
                todo.extend([(2*lo,lo+hi,2*den,depth+1),(lo+hi,2*hi,2*den,depth+1)])
                continue
            leaves += 1
            if out[-1][0] <= 0:
                fail.append((x4,lo,hi,den,len(out)-1))
            for j,(l,r) in enumerate(out):
                if mins[j] is None or l < mins[j][0]:
                    mins[j] = (l,x4,lo,hi,den)
    if x4 > -80:
        q,eq,p,ep = step(x4,q,eq,p,ep)
    if x4 in (160,80,0,-80):
        print("reached",F(x4,4),"leaves",leaves,"unresolved",len(fail),
              "seconds",round(monotonic()-t0,1),flush=True)
print("boxes evaluated",boxes,"terminal cells",leaves,"unresolved",len(fail),fail[:10])
for j in (0,1,4,8,12,16,24,32):
    if mins[j] is not None:
        l,x4,lo,hi,den = mins[j]
        print("order",j,"lower bound in millionths",l*10**6//B,
              "attained by enclosure for",F(x4,4)+F(lo,2*den),F(x4,4)+F(hi,2*den))
```
