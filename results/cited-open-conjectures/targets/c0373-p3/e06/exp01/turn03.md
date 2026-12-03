```python
from fractions import Fraction as F
from math import isqrt
from mpmath import iv

def ceildiv(a, b):
    return -((-a) // b)

# Enclose the Hastings–McLeod initial data; no files from earlier runs needed.
B0 = 1856
S0 = 1 << B0

def seed64():
    iv.prec = B0 + 64
    I = iv.mpf
    z = I(1024)/3
    term = a = v = I(1)
    for j in range(1, 681):
        term = -term*((6*j-5)*(6*j-1))/(72*j*z)
        dt = -term*(6*j+1)/(6*j-1)
        if j < 680:
            a += term
            v += dt
        else:
            a += I([-1, 1])*abs(term)
            v += I([-1, 1])*abs(dt)
    c = iv.exp(-z)/(2*iv.sqrt(iv.pi))
    x14 = iv.sqrt(iv.sqrt(I(64)))
    ai, nai1 = c*a/x14, c*v*x14
    eps = 2*ai**2/64
    def grid(y):
        ans = []
        for j, (sign, man, exp, _) in enumerate(y._mpi_):
            num = -int(man) if sign else int(man)
            exp += B0
            ans.append(num << exp if exp >= 0 else
                       (num//(1 << -exp) if j == 0 else ceildiv(num, 1 << -exp)))
        return ans
    l, u = grid(ai*(1+I([0, 1])*eps))
    b, d = grid(-nai1*(1+I([0, 3])*eps))
    return (l+u)//2, (b+d)//2, ceildiv(u-l, 2), ceildiv(d-b, 2)

def step(A, D, state, N=176):
    q, p, eq, ep = state
    co, sq = [q, (-p)//D], []
    for i in range(N-1):
        sq.append(sum(co[j]*co[i-j] for j in range(i+1))//S0)
        cube = sum(sq[j]*co[i-j] for j in range(i+1))//S0
        co.append((A*co[i]-(co[i-1] if i else 0)+2*D*cube)//
                  (D**3*(i+1)*(i+2)))
    c1 = sum(map(abs, co))
    low = D*D*(N+1)**3 + 2*(N+1)*(1+ceildiv(c1, S0))
    high = []
    for b in (1, 2, 3, 4, 5):
        c = sum(abs(v) << (b*j) for j, v in enumerate(co))
        high.append(ceildiv(ceildiv((abs(A)+(1 << b))*c, D)+ceildiv(2*c**3, S0*S0),
                            1 << (b*(N-1))))
    res = low+min(high)
    K = 1+isqrt(ceildiv(abs(A)+1, D)+ceildiv(6*(c1+S0)**2, S0*S0))
    e0 = max(eq, ceildiv(ep+D, K))
    assert K < 64*D
    err = ceildiv((e0+ceildiv(res, D*K))*(64*D)**64, (64*D-K)**64)
    assert err < S0
    return sum(co), -D*sum(i*v for i, v in enumerate(co)), err, K*err

state = seed64()
for A in range(128, 16, -1):
    state = step(A, 2, state)
def export(state, bits):
    d = 1 << (B0-bits)
    q, p, a, b = state
    return ((q-a)//d, ceildiv(q+a, d), (p-b)//d, ceildiv(p+b, d))
print("reusable s=8 seed: endpoints for q,q' scaled by 2^576:",
      export(state, 576), flush=True)
data = {64: state}
for A in range(64, -64, -1):
    state = step(A, 8, state)
    data[A-1] = state

B = 512
S = 1 << B
def initial(ix, state):
    q, p, eq, ep = state
    l, r = F(q-eq, S0), F(q+eq, S0)
    b, d = F(p-ep, S0), F(p+ep, S0)
    assert l > 0 and d < 0
    x = F(ix, 8)
    a, A = l*l, r*r
    u = d*d-max(x*a, x*A)-A*A
    U = b*b-min(x*a, x*A)-a*a
    assert u > 0
    mid, err = [], 0
    for lo, hi in [(a, A), (b/l, d/r), (a/U, A/u)]:
        m = ((lo+hi)*S)//2
        e = max(m-lo*S, hi*S-m)
        mid.append(m)
        err = max(err, ceildiv(e.numerator, e.denominator))
    return mid, err

def tail(a, b, n):
    suff = [0]*(len(b)+1)
    for i in range(len(b)-1, -1, -1):
        suff[i] = suff[i+1]+b[i]
    return sum(v*suff[max(0, min(len(b), n-i))] for i, v in enumerate(a))

def cv(a, b, i, start=0):
    return sum(a[j]*b[i-j] for j in range(start, i+1))

def base(ix, state, N):
    # t=2(s-ix/8), A=q^2, y=q'/q, g=q^2/u. All bounds below use |t|<=1.
    (a, b, c), e0 = initial(ix, state)
    A, y, g, w = [a], [b], [c], []
    for i in range(N+1):
        yg = 2*cv(y, g, i)+cv(g, g, i)
        w.append(A[i]+yg//S)
        if i == N:
            break
        x = ix*(S//8) if i == 0 else S//2 if i == 1 else 0
        A.append(cv(A, y, i)//((i+1)*S))
        y.append(((x+2*A[i])*S-cv(y, y, i))//(2*(i+1)*S))
        g.append(yg//(2*(i+1)*S))
    aa, bb, cc = [list(map(abs, v)) for v in (A, y, g)]
    na, nb, nc = [ceildiv(sum(v), S) for v in (aa, bb, cc)]
    K = max(na+nb+2, nb+2, nb+2*nc+3)
    res = N*(N+1)//2 + max(ceildiv(tail(aa, bb, N), S),
          aa[N]+ceildiv(tail(bb, bb, N), 2*S),
          ceildiv(2*tail(bb, cc, N)+tail(cc, cc, N), 2*S))
    E = (e0+res) << ceildiv(3*K, 2)
    if E >= S:
        raise ArithmeticError(("ODE bootstrap", ix, E.bit_length()-B))
    ew = E*(4+2*nb+4*nc)+N+1+ceildiv(2*tail(bb, cc, N+1)+tail(cc, cc, N+1), S)
    return w, ew

N, H = 180, 24
weights = [[ceildiv(S*(48-h)**j, 48**j) for j in range(N-2*h+1)]
           for h in range(H+1)]
def weighted(v, ws):
    return [ceildiv(abs(x)*y, S) for x, y in zip(v, ws)]

def verify(ix):
    p, e = base(ix, data[ix], N)
    bounds, centers = [], []
    for h in range(H+1):
        n = len(p)-1
        ws = weights[h]
        a = weighted(p, ws)
        spread = sum(a[1:])
        mP = p[0]-spread
        m, M = mP-e, p[0]+spread+e
        if m <= 0:
            raise ArithmeticError(("disc", ix, h, "center/spread/error in millionths",
                                  p[0]*10**6//S, ceildiv(spread*10**6, S),
                                  ceildiv(e*10**6, S)))
        bounds.append((m, M))
        centers.append((p[0]-e, p[0]+e))
        if h == H:
            break
        T = []
        for i in range(n):
            T.append(((i+1)*p[i+1]*S-cv(p, T, i, 1))//p[0])
        b = weighted(T, ws)
        res = ceildiv(n*p[0]+tail(a, b, n), S)
        et = ceildiv(res*S, mP)
        # Compare log(w/p)'' and (p'/p-T)' on the next disk by Cauchy.
        lost = a[-1]+a[-2]
        e += ceildiv(2*(2*48**2*ceildiv(e*S, m)+48*et), 1 << h)+lost+n
        p = [p[i]-(2*(i+1)*T[i+1]//(1 << h)) for i in range(n-1)]
    m, M = [F(z, S) for z in bounds[-1]]
    Q = (M+m/2)/(m/2)
    # The limiting radius is 1/12 in s; adjacent centers are 1/8 apart.
    delta0 = (F(48-H, 96)-F(1, 12))/5
    change = (2*Q+Q*Q)/delta0**2*F(32, 7*(1 << (H+1)))
    return bounds, centers, change/(m/2)

def millionceil(x):
    return ceildiv(x.numerator*10**6, x.denominator)
order = [-64, -32, 0, 32, 64]
order += [i for i in range(-64, 65) if i not in order]
ok, bad = {}, []
for ix in order:
    try:
        bb, cc, t = verify(ix)
        ok[ix] = bb, cc, t
        if ix in order[:5]:
            print("ix", ix, "center enclosures in millionths at h=0,12,24",
                  [(cc[h][0]*10**6//S, ceildiv(cc[h][1]*10**6, S))
                   for h in (0, 12, 24)], "tail fraction upper millionths",
                  millionceil(t), flush=True)
    except ArithmeticError as exc:
        bad.append(exc.args[0])
        if len(bad) <= 8:
            print("not certified", exc, flush=True)
    if len(ok)+len(bad) in (32, 64, 96):
        print("processed", len(ok)+len(bad), flush=True)
print("passed finite discs", len(ok), "all-depth", sum(v[2] < 1 for v in ok.values()),
      "out of", len(order))
if bad:
    print("first unsuccessful stage by center", [(v[1], v[2]) for v in bad])
if ok:
    print("minimum lower modulus and maximum upper modulus in millionths, h=0..24")
    print([(min(v[0][h][0] for v in ok.values())*10**6//S,
            ceildiv(max(v[0][h][1] for v in ok.values())*10**6, S))
           for h in range(H+1)])
    t, ix = max((v[2], ix) for ix, v in ok.items())
    print("worst tail fraction upper millionths", millionceil(t), "at ix", ix)
```
