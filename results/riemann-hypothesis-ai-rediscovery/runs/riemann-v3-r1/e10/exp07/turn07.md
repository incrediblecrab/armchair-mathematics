```python
from math import factorial

# Integer endpoints (l,h) denote [l/2^112,h/2^112].
Q = 1 << 112
def ceildiv(n, d): return -((-n) // d)
def rat(n, d=1): return (n*Q//d, ceildiv(n*Q, d))
def add(x,y): return (x[0]+y[0], x[1]+y[1])
def neg(x): return (-x[1],-x[0])
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    p = [a*b for a in x for b in y]
    return (min(p)//Q, ceildiv(max(p),Q))
def sq(x):
    l,h = x
    return ((0 if l <= 0 <= h else min(l*l,h*h))//Q, ceildiv(max(l*l,h*h),Q))
def divn(x,n): return (x[0]//n,ceildiv(x[1],n))
def invpos(x):
    assert x[0] > 0
    return (Q*Q//x[1],ceildiv(Q*Q,x[0]))
def pad(x,h): return (x[0]-h,x[1]+h)
Z,O = rat(0),rat(1)
CZ,CO = (Z,Z),(O,Z)
def ca(a,b): return (add(a[0],b[0]),add(a[1],b[1]))
def cs(a,b): return (sub(a[0],b[0]),sub(a[1],b[1]))
def cm(a,b):
    return (sub(mul(a[0],b[0]),mul(a[1],b[1])),
            add(mul(a[0],b[1]),mul(a[1],b[0])))
def sc(a,t): return (mul(a[0],t),mul(a[1],t))
def cdn(a,n): return (divn(a[0],n),divn(a[1],n))
def normsq(a): return add(sq(a[0]),sq(a[1]))
def cinv(a): return sc((a[0],neg(a[1])),invpos(normsq(a)))
def cpad(a,h): return (pad(a[0],h),pad(a[1],h))

# Log on [1,2] via 2*atanh(t), 0 <= t <= 1/3.
def log12(n,d):
    assert d <= n <= 2*d
    t = rat(n-d,n+d)
    t2, a, L = sq(t), Z, 48
    for j in reversed(range(L)):
        a = add(rat(1,2*j+1),mul(t2,a))
    lo,hi = mul(mul(rat(2),t),a)
    return (lo,hi+ceildiv(3*Q,3**(2*L+1)))
log2 = log12(2,1)
def logn(n):
    k = n.bit_length()-1
    return add(mul(rat(k),log2),log12(n,1<<k))

# Scaled exponential; rigorous degree-32 Taylor error before ten squarings.
def cexp(a):
    v = cdn(a,1024)
    assert normsq(v)[1] <= Q
    e = CO
    for j in reversed(range(1,33)):
        e = ca(CO,cdn(cm(v,e),j))
    e = cpad(e,ceildiv(3*Q,factorial(33)))
    for _ in range(10): e = cm(e,e)
    return e

# Euler--Maclaurin at N=128, through B16. Uniform on |s-s0| <= 1/2.
N,M = 128,30
T = rat(1783,16)
s0 = (rat(1,2),T)
assert logn(N)[1] < 5*Q
A,H = [CZ]*(M+1),[CZ]*(M+1)
for n in range(1,N+1):
    ell = neg(logn(n))
    coef = cexp(sc(s0,ell))
    for j in range(M+1):
        if n == N: H[j] = coef
        else: A[j] = ca(A[j],coef)
        coef = cdn(sc(coef,ell),j+1)
# |u log n| < 3, n^(-Re s0) <= 1, e^3 < 27.
etail = ceildiv(Q*27*3**(M+1),factorial(M+1))
def horner(a,u):
    v = a[-1]
    for b in reversed(a[:-1]): v = ca(b,cm(u,v))
    return v
ber = [(1,6),(-1,30),(1,42),(-1,30),(5,66),(-691,2730),(7,6),(-3617,510)]
bc = [rat(n,d*factorial(2*k)) for k,(n,d) in enumerate(ber,1)]
# sup |B16({x})|/16! <= 2*zeta(16)/(2*pi)^16 < 4/6^16.
# Each |s+j| <= 128 for 0 <= j < 16; 0 <= Re(s) <= 1.
# Integral remainder <= (4/6^16)*128^16*128^(1-16)/15.
emtail = ceildiv(Q*4*128,15*6**16)

def zeta_arc(u):
    s = ca(s0,u)
    C = ca(sc(cinv(cs(s,CO)),rat(N)),(rat(1,2),Z))
    rising = CO
    for j in range(15):
        rising = cm(rising,cdn(ca(s,(rat(j),Z)),N))
        if j%2 == 0: C = ca(C,sc(rising,bc[j//2]))
    main = cpad(horner(A,u),(N-1)*etail)
    nterm = cpad(horner(H,u),etail)
    return cpad(ca(main,cm(C,nterm)),emtail)

# Cover the CCW circle by four rational quarter-arcs. Certify on each
# subdivision one open axis half-plane containing the ENTIRE image.
def count_disk(dy,rad):
    assert max(map(abs,dy))+rad[1] <= Q//2
    labels, margins = [],[]
    def visit(quadrant,k,j):
        t = (j*Q//(1<<k),(j+1)*Q//(1<<k))
        t2 = sq(t)
        xy = sc((sub(O,t2),mul(rat(2),t)),invpos(add(O,t2)))
        for _ in range(quadrant): xy = (neg(xy[1]),xy[0])
        x,y = zeta_arc(ca((Z,dy),sc(xy,rad)))
        gaps = [x[0],y[0],-x[1],-y[1]]
        a = max(range(4),key=gaps.__getitem__)
        if gaps[a] >= Q//(1<<20):
            labels.append(a)
            margins.append(gaps[a])
        else:
            assert k < 20, "failed to certify boundary"
            visit(quadrant,k+1,2*j)
            visit(quadrant,k+1,2*j+1)
    for i in range(4): visit(i,0,0)
    # Adjacent half-planes share the image of their common endpoint.
    # Lift their axis directions by the unique increments in {-1,0,1}.
    steps = [(b-a+1)%4-1 for a,b in zip(labels,labels[1:]+labels[:1])]
    assert all(abs(n)<=1 for n in steps) and sum(steps)%4 == 0
    return sum(steps)//4,len(labels),(min(margins)<<20)//Q

holes = [rat(-13,32),rat(7,16)]
r = rat(1,256)
certs = [count_disk(Z,rat(31,64))]+[count_disk(y,r) for y in holes]
print("(zero count, number of arcs, lower bound on 2^20*|zeta|) =",certs)
assert [c[0] for c in certs] == [2,1,1]
assert holes[0][1]+r[1] < holes[1][0]-r[1]
assert all(max(map(abs,y))+r[1] < rat(31,64)[0] for y in holes)

# Each inner disk is reflection-invariant and has exactly one simple zero,
# so both zeros are on the critical line. Use their certified height intervals.
def column(dy):
    h = pad(dy,r[1])
    return (cinv((rat(3,2),neg(h))),cinv((rat(3,2),sub(O,h))))
x1,y1 = column(holes[0])
x2,y2 = column(holes[1])
det = normsq(cs(cm(x1,y2),cm(x2,y1)))
# Exact surviving matrix after excising the lower disk is column_2*column_2^*.
form = normsq(ca(sc(x2,rat(3)),cm((rat(-3),rat(-2)),y2)))
def enc(x): return (x[0]*2**24//Q,ceildiv(x[1]*2**24,Q))
assert det[0] > 0 and form[0] > 0
print("2^24 enclosures: outer det =",enc(det),"; one-hole toy-vector form =",enc(form))
print("one-hole determinant = 0 exactly; two-hole matrix = 0 exactly")
```
