```python
# Finite-mesh test of the same TW hypothesis. Test both point densities
# and cell probabilities, without identifying either with permutation counts.
from time import monotonic
import mpmath as mp

start = monotonic()
P, N = 1120, 136
S = 1 << P
zero, one = (0, 0), (S, 0)
iv = mp.iv
iv.dps = 235

def ceildiv(a, b):
    return -((-a)//b)

def add(x, y):
    return x[0]+y[0], x[1]+y[1]

def sub(x, y):
    return x[0]-y[0], x[1]+y[1]

def scale(x, n, d=1):
    m, rem = divmod(n*x[0], d)
    return m, ceildiv(abs(n)*x[1]+rem, d)

def dot(x, y, i):
    a = e = 0
    for r in range(i+1):
        m, u = x[r]
        n, v = y[i-r]
        a += m*n
        e += abs(m)*v+(abs(n)+v)*u
    return a >> P, (e >> P)+2

def mul(x, y):
    return dot([x], [y], 0)

def div(x, y):
    m,u = x
    n,v = y
    assert n > v
    a,rem = divmod(m*S, n)
    return a, ceildiv(rem+u*S+abs(a)*v, n-v)

def mag(x):
    return abs(x[0])+x[1]

def endpoint(t, up):
    sign, man, exp, _ = t
    n = -man if sign else man
    b = P+exp
    if b >= 0:
        return n << b
    return -((-n) >> -b) if up else n >> -b

def dyadic(x):
    l,r = x._mpi_
    l,r = endpoint(l, False), endpoint(r, True)
    m = (l+r)//2
    return m, max(m-l, r-m)

def exp_iv(x):
    m,e = x
    return dyadic(iv.exp(iv.mpf([m-e, m+e])/S))

def Kfactor(m):
    t = v = iv.mpf(1)
    for k in range(288):
        t = t*(4*m*m-9*(2*k+1)**2)/(9*8*144*(k+1))
        if k == 287:
            return v+iv.mpf([0,1])*t
        v += t

pref = iv.exp(-144)/(2*iv.sqrt(iv.pi))
a = dyadic(pref*Kfactor(1)/iv.sqrt(6))
b = dyadic(-pref*Kfactor(2)*iv.sqrt(6))
assert 8*mag(a)**2*(1 << 410) < 36*S*S
a = a[0], a[1]+ceildiv(mag(a), 1 << 410)
b = b[0], b[1]+ceildiv(mag(b), 1 << 410)

def horner(coeff, n, d):
    x = coeff[-1]
    for z in reversed(coeff[:-1]):
        x = add(z, scale(x, n, d))
    return x

si = 36*32
logF = zero  # subtracting log F(36) has no effect on any test
samples = {}
while si >= -20*32:
    R = 1 if si > 0 else 4
    c,v = [a,scale(b,1,R)], []
    for i in range(N+1):
        v.append(dot(c,c,i))
        if i+2 <= N:
            w = add(scale(c[i],si),scale(dot(c,v,i),64))
            if i:
                w = add(w,scale(c[i-1],32//R))
            c.append(scale(w,1,32*R*R*(i+1)*(i+2)))
    A = max(map(mag,c))
    D = 32*N*(N+1)
    assert (abs(si)+32//R)*S*S+D*A*A <= D*R*R*S*S
    U = sub(sub(mul(b,b),scale(v[0],si,32)),mul(v[0],v[0]))
    if si <= 24*32:
        samples[si] = (U,logF)
    if si == -20*32:
        break
    vu = [scale(z,1,i+1) for i,z in enumerate(v)]
    vf = [scale(z,1,i+2) for i,z in enumerate(vu)]
    # |v_i| <= (i+1)(A/S)^2, including past truncation, by the
    # coefficient induction just checked. Both integrated series use |t|<=1/8.
    tail = ceildiv(2*A*A,S*8**(N+1))
    stride = 4//R
    for r in range(1,stride+1):
        if r < stride and si-r > 24*32:
            continue
        t = horner(vf,-r*R,32)
        t = t[0], t[1]+tail
        lf = add(logF,sub(scale(U,-r,32),scale(t,r*r,1024)))
        if r == stride:
            logF = lf
        else:
            t = horner(vu,-r*R,32)
            t = t[0], t[1]+tail
            samples[si-r] = (add(U,scale(t,r,32)),lf)
    w,dw = c[-1],zero
    for z in reversed(c[:-1]):
        dw = add(w,scale(dw,-1,8))
        w = add(z,scale(w,-1,8))
    a = w[0], w[1]+ceildiv(2*A,8**(N+1))
    b = scale((dw[0],dw[1]+ceildiv(2*(N+2)*A,8**N)),R)
    si -= stride

assert set(samples) == set(range(-640,769))
assert all(u[0] > u[1] for u,_ in samples.values())

for den in (4,8,16,32):
    step = 32//den
    for kind in ("density","cell"):
        sites = list(range(-640+(step if kind=="cell" else 0),769,step))
        values = []
        for i in sites:
            U,lf = samples[i]
            v = U if kind=="density" else sub(one,exp_iv(sub(samples[i-step][1],lf)))
            assert v[0] > v[1]
            values.append(v)
        Q = []
        for p in range(1,len(sites)-1):
            i = sites[p]
            d2 = sub(add(samples[i-step][1],samples[i+step][1]),scale(samples[i][1],2))
            Q.append(mul(exp_iv(d2),div(mul(values[p-1],values[p+1]),
                                       mul(values[p],values[p]))))
        sites = sites[1:-1]
        for j in range(32):
            worst = max(m+e for m,e in Q)
            if j == 0:
                initial = ceildiv(10**12*worst,S)
            if worst >= S:
                bad = [(i,m-e>S) for i,(m,e) in zip(sites,Q) if m+e>=S]
                print("possible failure",den**6,kind,"L depth",j+1,
                      "(32s, strictly negative certificate for TW mesh)",bad[:12],flush=True)
                break
            if 8*worst <= 3*S:
                # The invariant propagates on the shrinking interior only.
                trim = (31-j)*step
                print(f"n={den**6} {kind}: max initial q <= {initial}/10^12; "
                      f"first 3/8 bound at j={j}, max q <= {ceildiv(10**12*worst,S)}/10^12; "
                      f"L^1..L^32 positive for {sites[0]+trim} <= 32s <= {sites[-1]-trim}",
                      flush=True)
                break
            gaps = [sub(one,z) for z in Q]
            new = []
            for p in range(1,len(Q)-1):
                t = div(Q[p],gaps[p])
                new.append(mul(mul(t,t),mul(gaps[p-1],gaps[p+1])))
            Q,sites = new,sites[1:-1]
        else:
            print("positive through 32 but no 3/8 bound",den**6,kind)
print("elapsed",round(monotonic()-start,1))
```
