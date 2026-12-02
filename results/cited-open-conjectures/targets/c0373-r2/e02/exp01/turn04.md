```python
# Certify the signs on the refined grid with outward-rounded dyadic intervals.
# No files or results from previous runs are needed.
from time import monotonic
import mpmath as mp

start = monotonic()
P, N = 1120, 136
S = 1 << P
zero = (0, 0)
# (m,e) encloses [(m-e)/S,(m+e)/S].
def ceildiv(a, b):
    return -((-a)//b)

def add(x, y):
    return x[0]+y[0], x[1]+y[1]

def sub(x, y):
    return x[0]-y[0], x[1]+y[1]

def scale(x, n, d=1):
    m, e = x
    a, rem = divmod(n*m, d)
    return a, ceildiv(abs(n)*e+rem, d)

def dot(x, y, i, first=0):
    a = e = 0
    for r in range(first, i+1):
        m, u = x[r]
        n, v = y[i-r]
        a += m*n
        e += abs(m)*v + (abs(n)+v)*u
    return a >> P, (e >> P)+2

def mul(x, y):
    return dot([x], [y], 0)

def div(x, y):
    m, u = x
    n, v = y
    assert n > v
    a, rem = divmod(m*S, n)
    return a, ceildiv(rem+u*S+abs(a)*v, n-v)

def magni(x):
    return abs(x[0])+x[1]

def iv_endpoint(t, up):
    sign, man, exp, _ = t
    n = -man if sign else man
    b = P+exp
    if b >= 0:
        return n << b
    return -((-n) >> -b) if up else n >> -b

def from_iv(x):
    l, r = x._mpi_
    l, r = iv_endpoint(l, False), iv_endpoint(r, True)
    m = (l+r)//2
    return m, max(m-l, r-m)

# At x=36 the Airy Bessel-K argument is 144. The K integral has the
# binomial factor (1+t/288)^(nu-1/2); its adjacent Taylor sums bound it
# on t>=0 (Taylor's integral remainder). Integrate those sums termwise.
iv = mp.iv
iv.dps = 235
def Kfactor(m):
    t = v = iv.mpf(1)
    for k in range(288):
        t = t*(4*m*m-9*(2*k+1)**2)/(9*8*144*(k+1))
        if k == 287:
            return v+iv.mpf([0,1])*t
        v += t

pref = iv.exp(-144)/(2*iv.sqrt(iv.pi))
a = from_iv(pref*Kfactor(1)/iv.sqrt(6))
b = from_iv(-pref*Kfactor(2)*iv.sqrt(6))

# For A=Ai and u=q/A, (A^2 u')'=2 A^4 u^3, u(+infinity)=1.
# -A'/A >= sqrt(x) by A'^2-x A^2=int_x^infinity A^2.
# While 0<u<=2 this gives |u'|<=4 A^2/sqrt(x), |u-1|<=2 A^2/x.
# Continuation gives u<=2 throughout x>=36; both relative initial
# errors, for q and q', are at most 8 A(36)^2/36.
assert 8*magni(a)**2*(1 << 410) < 36*S*S
a = a[0], a[1]+ceildiv(magni(a), 1 << 410)
b = b[0], b[1]+ceildiv(magni(b), 1 << 410)

def jet(si, R, a, b):
    # si=32*s; c_i is the Taylor coefficient in t=R*(x-s).
    c, v = [a, scale(b, 1, R)], []
    for i in range(N+1):
        v.append(dot(c, c, i))
        if i+2 <= N:
            w = add(scale(c[i], si), scale(dot(c, v, i), 64))
            if i:
                w = add(w, scale(c[i-1], 32//R))
            c.append(scale(w, 1, 32*R*R*(i+1)*(i+2)))
    return c, v

def step(si, R, c):
    A = max(map(magni, c))
    # If |c_i|<=A/S through N, the same bound follows inductively at
    # every higher index: the cubic convolution has binom(i+2,2) terms.
    D = 32*N*(N+1)
    assert (abs(si)+32//R)*S*S+D*A*A <= D*R*R*S*S
    w, d = c[-1], zero
    for z in reversed(c[:-1]):
        d = add(w, scale(d, -1, 8))
        w = add(z, scale(w, -1, 8))
    # Geometric remainder bounds at t=-1/8 for q and dq/dt.
    w = w[0], w[1]+ceildiv(2*A, 8**(N+1))
    d = d[0], d[1]+ceildiv(2*(N+2)*A, 8**N)
    return w, scale(d, R)

def log_second(z):
    g = []
    for i in range(len(z)-1):
        w = scale(z[i+1], i+1)
        if i:
            w = sub(w, dot(z, g, i, 1))
        g.append(div(w, z[0]))
    return [scale(g[i+1], i+1) for i in range(len(g)-1)]

rows = [[] for _ in range(33)]
unresolved = []
si = 36*32
while si >= -20*32:
    R = 1 if si > 0 else 4
    c, v = jet(si, R, a, b)
    if si <= 24*32 and si % 4 == 0:
        U = sub(sub(mul(b,b), scale(v[0], si, 32)), mul(v[0],v[0]))
        if U[0] <= U[1]:
            unresolved.append((si, -1))
        else:
            z = [U]+[scale(v[i], -1, R*(i+1)) for i in range(68)]
            B = [sub(v[i], scale(g, R*R)) for i,g in enumerate(log_second(z))]
            base = B[0]
            for j in range(33):
                m,e = B[0]
                if m <= e:
                    unresolved.append((si, j))
                    break
                ratio = div(B[0], base)
                rows[j].append((si, m-e, m+e, ratio[0]-ratio[1],
                                ratio[0]+ratio[1]))
                if j == 32:
                    break
                B = [sub(B[i], scale(g, R*R, 1 << (j+1)))
                     for i,g in enumerate(log_second(B))]
    if si == -20*32:
        break
    a,b = step(si, R, c)
    si -= 4//R

def bounds(row, l, u, digs=15):
    lo = min(w[l] for w in row)
    t = min(row, key=lambda w:w[u])
    return (lo*10**digs//S, ceildiv(t[u]*10**digs,S), t[0])

print("certified positive site-depth pairs:", sum(map(len,rows)), "of", 353*33)
print("unresolved (32*s, first depth):", unresolved[:20], "count", len(unresolved))
print("bounds format: floor lower, ceil upper (both /10^15), 32*s at least upper bound")
for j in (0,1,2,4,8,16,24,32):
    if rows[j]:
        print(j, "sites", len(rows[j]), "min B", bounds(rows[j],1,2),
              "min B/B0", bounds(rows[j],3,4))
print("elapsed", round(monotonic()-start,1))
```
