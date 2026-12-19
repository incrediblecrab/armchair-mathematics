```python
from math import factorial
from time import monotonic
from mpmath import iv
from mpmath.libmp import to_int, round_floor, round_ceiling

iv.dps = 205
I, Z = iv.mpf, iv.mpc
B = 1 << 590
one, zero = (B, 0, 0), (0, 0, 0)
S = (-6, -4, -2, -1, 1, 2, 4, 6)

# (x,y,e) encloses the complex l1-ball of radius e/B about (x+iy)/B.
def add(a,b):
    return a[0]+b[0], a[1]+b[1], a[2]+b[2]

def sub(a,b):
    return a[0]-b[0], a[1]-b[1], a[2]+b[2]

def mul(a,b):
    x,y,e = a
    u,v,f = b
    return ((x*u-y*v)//B, (x*v+y*u)//B,
            3+((abs(x)+abs(y))*f+(abs(u)+abs(v)+f)*e)//B)

def inv(a):
    x,y,e = a
    h = x*x+y*y
    assert h
    u,v = (B*B*x)//h, (-B*B*y)//h
    A = abs(u)+abs(v)+2
    assert A*e < B*B, ("unresolved denominator", e.bit_length())
    return u,v,3+A*A*e//(B*B-A*e)

def interval_ends(v):
    l,h = (v*B)._mpi_
    return to_int(l,round_floor), to_int(h,round_ceiling)

def ball(v):
    l,h = interval_ends(v.real)
    p,q = interval_ends(v.imag)
    x,y = (l+h)//2,(p+q)//2
    return x,y,h-x+q-y

def widen(a,e):
    return a[0],a[1],a[2]+e

def ceildiv(a,b):
    return -((-a)//b)

def seeds(m,j):
    # At t0 obtain J_j(2t0), J_{j+1}(2t0) by the Bessel coefficient
    # circle exp(5/m), with 128m trapezoidal nodes. Shift to exp(2/m)
    # and exp(8/m) to bound the two alias sums.
    t0=m**3
    M=128*m
    a=I(5)/m
    sh=(iv.exp(a)-iv.exp(-a))/2
    ch=(iv.exp(a)+iv.exp(-a))/2
    def env(c):
        t=I(c)/m
        return iv.exp(t0*(iv.exp(t)-iv.exp(-t))-j*t)
    eta=iv.exp(-I(384))
    alias=(env(2)+env(8))*eta/(1-eta)
    # For omitted angles |phi|>=2*pi*329/M, use monotonicity of cos.
    tail=iv.exp(2*t0*sh*iv.cos(2*iv.pi*329/M)-j*a)
    E=alias+tail
    v=w=I(0)
    for l in range(329):
        phi=2*iv.pi*l/M
        amp=(1 if l==0 else 2)*iv.exp(2*t0*sh*iv.cos(phi)-j*a)/M
        phase=2*t0*ch*iv.sin(phi)-j*phi
        v+=amp*iv.cos(phase)
        w+=amp*iv.exp(-a)*iv.cos(phase-phi)
    v+=I([-1,1])*E
    w+=I([-1,1])*E

    # Taylor coefficients at t=t0+10x, by the two Bessel derivative identities.
    cv,cw=[],[]
    pv=pw=I(0)
    D=240
    for h in range(D+1):
        cv.append(ball(v))
        cw.append(ball(w))
        nv=(10*(j-h)*v-20*t0*w-200*pw)/(t0*(h+1))
        nw=(20*t0*v+200*pv-10*(j+1+h)*w)/(t0*(h+1))
        pv,pw,v,w=v,w,nv,nw

    # Cauchy on |t-t0|=64; |z-1/z|<=2cosh(a) on the coefficient circle.
    rem=env(5)*iv.exp(128*ch)*(I(9)/64)**(D+1)/(1-I(9)/64)
    assert rem < I(10)**-175
    return cv,cw

def test(m):
    start=monotonic()
    t0,n=m**3,m**6
    N=16*t0
    assert n%N==0
    J=2*t0+32*m
    K=[2*t0+s*m for s in S]
    needed={k+h for k in K for h in (-2,-1,0,1)}
    bottom=min(needed)
    cv,cw=seeds(m,J)
    sums={j:[0,0] for j in needed}
    # Alternating Stirling remainder in the normalized coefficient weight.
    logfac=I(1)/(12*n)-I(1)/(360*n**3)+I(1)/(1260*n**5)
    pref=iv.sqrt(2*iv.pi)/16*iv.exp(logfac+I([-1,0])/(1680*n**7))

    for r in range(45):
        theta=2*iv.pi*r/N
        t=t0*Z(iv.cos(theta/2),iv.sin(theta/2))
        assert abs(t-t0)<9
        x=ball((t-t0)/10)
        v,w=cv[-1],cw[-1]
        for c,d in zip(reversed(cv[:-1]),reversed(cw[:-1])):
            v,w=add(c,mul(x,v)),add(d,mul(x,w))
        # H_j=(J_{j+1+i+l}), u_j=(J_{j+i}), Bessel argument 2t.
        # beta_j=e0^T (I-H_j^2)^(-1) u_j. Indeed H_{j-1}^2=H_j^2+u_j u_j^T;
        # the rank-one inverse formula and first principal minors give the
        # square as 1-Q_{j+1}Q_{j-1}/Q_j^2. The sign follows at t near zero
        # and then by meromorphic continuation.
        a=I(5)/m
        sh=(iv.exp(a)-iv.exp(-a))/2
        # Maximum of Re[t(z-1/z)] on |z|=exp(a) is
        # 2 sqrt((t0 sinh(a))^2 + Im(t)^2).
        U=iv.exp(2*t0*sh+81/(t0*sh)-J*a)
        H=U/(1-iv.exp(-2*a))
        u=U/iv.sqrt(1-iv.exp(-2*a))
        assert 2*(H**2*u/(1-H**2)+I(10)**-175)<I(10)**-142
        assert 8*(iv.exp(H**2)-1)<I(10)**-94
        er=ceildiv(B,10**142)
        v,w=widen(v,er),widen(w,er)
        diff=sub(v,w)
        Q=widen(one,ceildiv(B,10**94))
        c=widen(zero,ceildiv(B,10**94))  # Q_j/Q_{j+1}-1
        jt=ball(J/t-2)
        it=ball(1/t)
        wt=ball((1 if r==0 else 2)*pref*
                iv.exp(n*Z(iv.cos(theta)-1,iv.sin(theta))))
        for j in range(J,bottom-1,-1):
            if j in needed:
                y=mul(Q,wt)
                sums[j][0]+=y[0]-y[2]
                sums[j][1]+=y[0]+y[2]
            if j==bottom:
                break
            sq=mul(v,v)
            c=sub(c,mul(add(one,c),sq))
            Q=mul(Q,add(one,c))
            # Discrete Painleve II in first-difference form; avoids interval
            # amplification from subtracting nearly equal consecutive betas.
            diff=add(diff,mul(mul(v,add(jt,add(sq,sq))),inv(sub(one,sq))))
            v=add(v,diff)
            jt=sub(jt,it)

    # Aliases are nonnegative and total <1e-50 by the two factorial-ratio
    # bounds of turn 1 (t0>=512). Equation (2.9) bounds each omitted sample
    # by (3/16)exp(-n sin(pi*r/N)^2). For 45<=r<=64 use sin>=3r/N;
    # thereafter use sin>=2r/N. Sum both geometric majorants.
    alias=iv.exp(-I(N)*(N+1)/(2*(n+N)))+iv.exp(-I(N)*(N-1)/(2*n))
    trunc=I(3)/8*(iv.exp(-I(9)*45**2/256)/(1-iv.exp(-I(9)*91/256))+
                    iv.exp(-I(65)**2/64)/(1-iv.exp(-I(131)/64)))
    assert trunc+2*alias < I(10)**-27
    err=ceildiv(B,10**27)
    den=10**26
    A={j:((lo-err)*den//B,ceildiv((hi+err)*den,B)) for j,(lo,hi) in sums.items()}
    print("m,n =",m,n,"; cumulative denominator 10^26; gap denominator 10^52",flush=True)
    for s,k in zip(S,K):
        a=[A[j] for j in range(k-2,k+2)]
        masses=[(v[0]-u[1],v[1]-u[0]) for u,v in zip(a,a[1:])]
        if min(l for l,h in masses)<=0:
            print("unresolved mass",s,k,a,flush=True)
            continue
        (xl,xh),(yl,yh),(zl,zh)=masses
        gl,gh=yl*yl-xh*zh,yh*yh-xl*zl
        print("s,k",s,k,"CDF",a,"gap",gl,gh,"relative / 10^12",
              10**12*gl//(yl*yl),ceildiv(10**12*gh,yh*yh),flush=True)
    print("seconds",round(monotonic()-start,2),flush=True)

for m in (8,16,32,64,96):
    test(m)
```
