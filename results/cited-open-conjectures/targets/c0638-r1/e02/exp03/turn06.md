```python
from math import factorial
from time import monotonic
from mpmath import iv

iv.dps = 75
D, W, R = 1 << 100, 1 << 170, 96

def digit(x, scale):
    x = scale*x
    a, b = int(x.a), int(x.b)
    assert abs(a-b) <= 1
    return a

def real_bessel_rows(m):
    # Obtain all real-axis Taylor data without a factorial of order m^3.
    h, K = m**3, 128*m
    bottom, top = 2*h-1-R, 2*h+27*m+R
    sums = [0]*(top-bottom+1)
    eta = iv.mpf(1)/m
    out, inn = iv.exp(eta), iv.exp(-eta)
    for t in range(451):
        phi = 2*iv.pi*t/K
        c, s = iv.cos(phi), iv.sin(phi)
        weight = iv.exp(iv.mpc(h*(out-inn)*c-bottom*eta,
                               h*(out+inn)*s-bottom*phi))*(2 if t else 1)/K
        a, b = digit(weight.real, W), digit(weight.imag, W)
        u, v = digit(inn*c, W), digit(-inn*s, W)
        for i in range(len(sums)):
            sums[i] += a
            a, b = (a*u-b*v)//W, (a*v+b*u)//W

    # Trapezoidal aliases at frequency j+qK: use |J_s|<=1 for q<0,
    # and radius exp(2/m) for q>0. Uniform total error <exp(-113).
    # At discarded nodes the absolute integrand is at most
    # exp(6-4*m^2*phi^2/pi^2) < exp(-190). Each retained starting
    # weight has modulus <1, and its rotation has modulus <1.
    # Per rotation the two-coordinate digit error grows by at most 10/W.
    assert 20 <= m <= 100 and 451*(10*len(sums)+5)*D < W//4
    row = [a//(W//D) for a in sums]
    length = top-bottom+1-2*R
    rows = []
    for r in range(R+1):
        a = R-r
        rows.append(row[a:a+length])
        row = [(x-y)//2 for x,y in zip(row,row[2:])]
    return list(zip(*rows))

def complex_digits(data, u, ell):
    if not ell:
        return [r[0] for r in data], [0]*len(data)
    z = iv.mpc(1)
    ar, ai = [], []
    for r in range(R+1):
        ar.append(digit(z.real,D))
        ai.append(digit(z.imag,D))
        z = z*(2*u)/(r+1)
    return ([sum(map(int.__mul__,row,ar))//D for row in data],
            [sum(map(int.__mul__,row,ai))//D for row in data])

def moments(x,y,m):
    L = len(x)
    e1, tau = [], []
    for j in range(4):
        rr=ii=tt=0
        for w,(a,b) in enumerate(zip(x[j:],y[j:]),1):
            rr+=w*(a*a-b*b); ii+=w*2*a*b; tt+=w*(a*a+b*b)
        e1.append((rr,ii)); tau.append(tt)
    fr,fi,fa = [0]*4,[0]*4,[0]*4
    anchor0 = [[(0,0)]*L for _ in range(4)]
    anchorm = [[(0,0)]*L for _ in range(4)]
    for d in range(L):
        dr=di=er=ei=sr=si=sa=0
        mult = 1 if not d else 2
        head = [(0,0)]*(m+4)
        for i in range(L-d-1,-1,-1):
            a,b,c,e = x[i],y[i],x[i+d],y[i+d]
            ac,be,ae,bc = a*c,b*e,a*e,b*c
            dr+=ac-be; di+=ae+bc
            er+=ac+be; ei+=bc-ae
            sr+=dr*dr-di*di; si+=2*dr*di; sa+=er*er+ei*ei
            if i<m+4:
                head[i] = er,ei
                if i<4:
                    fr[i]+=mult*sr; fi[i]+=mult*si; fa[i]+=mult*sa
        for j in range(4):
            anchor0[j][d] = head[j]
            if m+d<L:
                anchorm[j][m+d] = head[j+m]
            if 0<d<=m:
                a,b = head[j+m-d]
                anchorm[j][m-d] = a,-b
    for j in range(4):
        a,b = e1[j]
        er,ei = a*a-b*b-fr[j],2*a*b-fi[j]
        t,eb = tau[j],tau[j]**2-fa[j]
        assert t>0 and eb>=0
        # Work with B=(D*H)(D*H)*. Project its Gram vectors onto the
        # span of vectors 0 and m. The sum of eigenvalues after the two
        # largest is at most the resulting residual squared norm rr/det.
        g, v = anchor0[j], anchorm[j]
        A, T, (ur,ui) = g[0][0], v[m][0], g[m]
        det = A*T-ur*ur-ui*ui
        assert det>0 and v[0]==(ur,-ui)
        rr = t*det
        for (c,d),(e,f) in zip(g,v):
            rr -= T*(c*c+d*d)+A*(e*e+f*f)-2*((c*e+d*f)*ur+(d*e-c*f)*ui)
        assert 0<=rr<=t*det
        # e3(B) <= e2(B)*sum_{i>=3}lambda_i. When tr(B)/D^2<1,
        # the sum of all omitted absolute exterior traces is at most
        # 2*e3(B)/D^6, by the exterior-power HS inequality.
        tail = iv.mpf(eb*rr)/(det*D**6)
        yield a,b,er,ei,t,tail

def run(m):
    h=m**3; n=h*h; k=2*h; K=12*h
    assert 2*14**(R+1)*2**75 < factorial(R+1)
    data = real_bessel_rows(m)
    acc = [iv.mpf(0) for _ in range(4)]
    for ell in range(41):
        theta=2*iv.pi*ell/K
        sh=iv.sin(theta/2)
        ab=iv.exp(-n*sh**2)
        trivial=iv.mpf([-ab.b,ab.b])
        if ell>=24:
            vals=[trivial]*4
        else:
            u=iv.mpc(h*(iv.cos(theta/2)-1),h*sh)
            weight=iv.exp(iv.mpc(-2*n*sh**2,n*(iv.sin(theta)-theta)))
            x,y=complex_digits(data,u,ell)
            vals=[]
            for a,b,er,ei,t,tail in moments(x,y,m):
                if t>=D**2:
                    vals.append(trivial)
                    continue
                re=1-iv.mpf(a)/D**2+iv.mpf(er)/(2*D**4)
                im=-iv.mpf(b)/D**2+iv.mpf(ei)/(2*D**4)
                center=weight.real*re-weight.imag*im
                # |2u|<14; Taylor and digit errors are <2^-68 per
                # retained entry. At order 2h+27m+r the radius exp(2/m)
                # bounds |J| by exp(3+49/(2m^2)-54-2r/m).
                # The HS error is <4*(27m+3)*2^-68 < 2^-53.
                radius=abs(weight)*(tail+iv.mpf(30)/2**53)
                val=center+iv.mpf([-radius.b,radius.b])
                lo,hi=max(val.a,trivial.a),min(val.b,trivial.b)
                assert lo<=hi
                vals.append(iv.mpf([lo,hi]))
        for j in range(4):
            acc[j]+=(2 if ell else 1)*vals[j]

    norm=iv.sqrt(2*iv.pi*n)/K*iv.exp(1/iv.mpf([12*n,12*n+1]))
    assert K*(K-1)>96*(n+K)
    outer=4*iv.exp(-iv.mpf(41**2)/36)
    A=[norm*(v+iv.mpf([-outer.b,outer.b]))+iv.mpf([-iv.mpf(1)/2**67,0])
       for v in acc]
    p=[b-a for a,b in zip(A,A[1:])]
    assert all(v.a>0 for v in p)
    gap=p[1]**2-p[0]*p[2]
    def bounds(z):
        q=10**12*z
        return int(q.a)-1,int(q.b)+1
    scaled=bounds(m**4*gap)
    if m==24:
        assert scaled[0]>=3869132686 and scaled[1]<=3875196268
    print((m,n,k),"m^4 G/(n!)^2",scaled,"relative gap",bounds(gap/p[1]**2),
          "m^2 C",bounds(-m*m*iv.log(1-gap/p[1]**2)),
          "m*p",[bounds(m*v) for v in p],"(units 10^-12)",flush=True)

start=monotonic()
for m in (24,21,22,23,32,48,64,80,96):
    run(m)
    elapsed=monotonic()-start
    print("elapsed", round(elapsed,1), flush=True)
    if elapsed>155:
        break
```
