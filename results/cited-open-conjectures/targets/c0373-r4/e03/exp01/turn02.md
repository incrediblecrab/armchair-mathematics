```python
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import isqrt
from operator import mul
from time import monotonic
import mpmath as mp

# Certify the grid-point signs, including the Hastings-McLeod shooting error.
getcontext().prec = 200
iv = mp.iv
iv.dps = 235
S = 10**188
ERR = 10**645
B = 1 << 720
J = 32

def ceilf(x):
    return -((-x.numerator)//x.denominator)

def up(x, den):
    return F(ceilf(x*den), den)

def dec(x):
    return D(x.numerator)/D(x.denominator)

def endpoints(v):
    def unpack(t):
        sign, mant, exp, _ = t
        return F((-1)**sign * mant) * F(2)**exp
    return tuple(map(unpack, v._mpi_))

def boundary():
    # Positive-real Airy expansions, with first-omitted-term error bounds.
    z = iv.mpf(1024)/3
    pref = iv.exp(-z)/(2*iv.sqrt(iv.pi)*iv.sqrt(8))
    a = b = t = iv.mpf(1)
    for k in range(1, 231):
        t = -t*((6*k-5)*(6*k-1))/(72*k*z)
        v = -t*(6*k+1)/(6*k-1)
        if k == 230:
            a += iv.mpf([-1, 1])*abs(t)
            b += iv.mpf([-1, 1])*abs(v)
        else:
            a += t
            b += v
    out = []
    for val in (pref*a, -8*pref*b):
        l, r = endpoints(val)
        assert max(abs(l), abs(r)) < F(1, 10**147)
        mid = dec((l+r)/2)
        # For x>=64, Ai(x+t)<=Ai(x)e^(-8t). The Airy Volterra
        # kernel is <=Ai(x)(t-x)/Ai(t) for t>=x. Bootstrapping
        # q<=2Ai gives |q-Ai|<=Ai^3/16; differentiation gives
        # |q'-Ai'|<=|Ai'|Ai^2/16 + Ai^3/2.
        out.extend((mid, max(abs(F(mid)-l), abs(F(mid)-r))+F(1, 10**435)))
    return out

def conv(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, t in enumerate(a):
        if t:
            for j, v in enumerate(b):
                c[i+j] += t*v
    return c

def step(x4, q, eq, p, ep):
    # A(t) approximates q(x-t/4)/q(x); verify its ODE residual exactly.
    x = D(x4)/4
    a, b = [D(1), -p/(4*q)], []
    v = 2*q*q
    for i in range(480):
        b.append(sum(map(mul, a[:i+1], a[i::-1])))
        cubic = sum(map(mul, a[:i+1], reversed(b)))
        a.append((x*a[i] - (a[i-1]/4 if i else 0) + v*cubic)
                 /(16*(i+1)*(i+2)))
        if i >= 16 and max(map(abs, a[-8:])) < D("1e-177"):
            break
    else:
        raise ArithmeticError(("step degree", x4))
    A = [int(t.scaleb(188).to_integral_value()) for t in a]
    C = conv(conv(A,A),A)
    qf, pf = F(q), F(p)
    n, d = qf.as_integer_ratio()
    coef = d*d*S*S
    pad = A+[0]*(len(C)+3-len(A))
    residual = sum(abs(coef*(64*(i+2)*(i+1)*pad[i+2] - x4*pad[i]
                             + (pad[i-1] if i else 0)) - 8*n*n*t)
                   for i,t in enumerate(C))
    # Physical residual sup |qtilde'' - s*qtilde - 2*qtilde^3|.
    eta = abs(qf)*F(residual, 4*coef*S)
    amp = abs(qf)*F(sum(map(abs,A)), S)
    lip = F(max(abs(x4),abs(x4-1)),4) + 6*(amp+1)**2
    w = isqrt(ceilf(lip))+1
    e0 = max(eq, (ep+abs(pf+4*qf*F(A[1],S)))/w)
    # While |q-qtilde|<=1, Gronwall in max(|dq|,|dp|/w).
    exp_upper = up(F(1024, 1024-w)**256, 10**8)
    e = exp_upper*(e0+eta/(4*w))
    assert e < 1
    qend = qf*F(sum(A),S)
    pend = -4*qf*F(sum(i*t for i,t in enumerate(A)),S)
    qnew, pnew = dec(qend), dec(pend)
    return (qnew, up(e+abs(F(qnew)-qend), ERR),
            pnew, up(w*e+abs(F(pnew)-pend), ERR))

# Fixed-point intervals: tuple (l,r) means [l/B,r/B].
def box(l, r):
    l, r = l*B, r*B
    return l.numerator//l.denominator, ceilf(r)

def plus(a,b): return a[0]+b[0], a[1]+b[1]
def minus(a,b): return a[0]-b[1], a[1]-b[0]
def timesi(a,i): return a[0]*i, a[1]*i
def divi(a,i): return a[0]//i, -((-a[1])//i)

def product(a,b):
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
    out = []
    for i,t in enumerate(a):
        out.append(product(minus(t,dot(b[1:i+1],out[::-1])),inv))
    return out

def certificate(x4,q,eq,p,ep):
    ql, qr = F(q)-eq, F(q)+eq
    assert ql > 0
    ys = [v/u for v in (F(p)-ep,F(p)+ep) for u in (ql,qr)]
    y, q2 = box(min(ys),max(ys)), box(ql**2,qr**2)
    xx = (x4*(B//4),)*2
    a, b = [(B,B), y], []
    for i in range(2*J+2):
        b.append(dot(a[:i+1],a[i::-1]))
        if i < 2*J:
            v = plus(product(xx,a[i]),product(timesi(q2,2),dot(a[:i+1],b[::-1])))
            a.append(divi(plus(v,a[i-1]) if i else v,(i+1)*(i+2)))
    u = [minus(minus(product(y,y),xx),q2)] + [
        divi((-v[1],-v[0]),i+1) for i,v in enumerate(b[:-1])]
    w = quotient(b,u)
    d = [plus(product(q2,b[i]),timesi(w[i+1],i+1)) for i in range(len(w)-1)]
    results = []
    for j in range(J+1):
        results.append(d[0])
        if d[0][0] <= 0 or j == J:
            break
        g = quotient([timesi(t,i) for i,t in enumerate(d) if i],d)
        d = [minus(d[i],divi(timesi(g[i+1],i+1),1<<(j+1))) for i in range(len(g)-1)]
    return results

t0 = monotonic()
q,eq,p,ep = boundary()
data = {}
for x4 in range(256,-81,-1):
    if x4 <= 160:
        data[x4] = certificate(x4,q,eq,p,ep)
        if data[x4][-1][0] <= 0:
            print("inconclusive enclosure", F(x4,4), len(data[x4])-1,
                  tuple(float(F(t,B)) for t in data[x4][-1]), flush=True)
            break
    if x4 > -80:
        q,eq,p,ep = step(x4,q,eq,p,ep)
print("centers",len(data),"certified positive signs",
      sum(v[0]>0 for row in data.values() for v in row),
      "seconds",round(monotonic()-t0,1))
for j in (0,1,4,8,16,24,32):
    vals = [(row[j],k) for k,row in data.items() if j<len(row)]
    if not vals:
        continue
    (l,r), k = min(vals)
    print("order",j,"minimizing grid point certified",
          all(r < z[0] for z,i in vals if i!=k),
          "s",F(k,4),"min enclosure /10^15",
          l*10**15//B,-((-r*10**15)//B))
print("largest enclosure width, rounded up in units of 10^-30:",
      max(-((-(r-l)*10**30)//B) for row in data.values() for l,r in row))
```
