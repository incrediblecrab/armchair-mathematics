```python
from math import factorial
from time import monotonic
from mpmath import iv

# Direct fixed-size Fourier coefficient extraction from the four determinants.
# Interval scalars enclose the roots of unity and exponential weights. All
# Hankel traces, including the cancellation in each second minor, use integers.
iv.dps = 65
D, R = 1 << 100, 96
S = 10**12

def ceildiv(x, y):
    return -((-x)//y)

def digit(x):
    y = D*x
    a, b = int(y.a), int(y.b)
    assert abs(a-b) <= 1
    return a  # error < 2/D, including for negative x

def split(a, b, ratio):
    if b == a+1:
        p, q = ratio(a)
        return p, q, q
    c = (a+b)//2
    p, q, t = split(a, c, ratio)
    u, v, w = split(c, b, ratio)
    return p*u, q*v, t*v+p*w

def taylor_data(m):
    h = m**3
    lo, hi = 2*h-1, 2*h+27*m
    bot, top = lo-R, hi+R
    guard = 1 << (4*(top-bot+5))
    W = D*guard
    def seed(s):
        end = 3*h + W.bit_length() + 80
        p,q,t = split(0, end, lambda e: (-h*h, (e+1)*(s+e+1)))
        a,b = W*h**s, factorial(s)*q
        assert end > h and a*abs(p) <= b
        return a*t//b
    x,y = seed(top),seed(top+1)
    ex = ey = 2
    row = []
    for s in range(top, bot-1, -1):
        assert ex < guard
        row.append(x//guard)
        x,y = s*x//h-y,x
        ex,ey = ceildiv(abs(s)*ex,h)+ey+1,ex
    row.reverse()
    length = hi-lo+1
    rows = []
    for r in range(R+1):
        a = R-r
        rows.append(row[a:a+length])
        row = [(x-y)//2 for x,y in zip(row,row[2:])]
    # Row r approximates 2^-r (d/dh)^r J_s(2h) with error <=(r+2)/D.
    return list(zip(*rows))

def hankel_digits(data, u, ell):
    if ell == 0:
        return [r[0] for r in data], [0]*len(data)
    z = iv.mpc(1)
    ar, ai = [], []
    for r in range(R+1):
        ar.append(digit(z.real))
        ai.append(digit(z.imag))
        z = z*(2*u)/(r+1)
    return ([sum(map(int.__mul__, row, ar))//D for row in data],
            [sum(map(int.__mul__, row, ai))//D for row in data])

def moments(x,y):
    # For threshold offset j, H_ab=(x+iy)[j+a+b]/D.  All four
    # tr(H^4) and tr((HH*)^2) come from suffix dot products.
    L = len(x)
    e1, tau = [], []
    for j in range(4):
        rr=ii=tt=0
        for w,(a,b) in enumerate(zip(x[j:],y[j:]),1):
            rr+=w*(a*a-b*b); ii+=w*2*a*b; tt+=w*(a*a+b*b)
        e1.append((rr,ii)); tau.append(tt)
    fr,fi,fa = [0]*4,[0]*4,[0]*4
    for d in range(L):
        dr=di=er=ei=0
        sr=si=sa=0
        mult = 1 if d==0 else 2
        for i in range(L-d-1,-1,-1):
            a,b,c,e = x[i],y[i],x[i+d],y[i+d]
            ac,be,ae,bc = a*c,b*e,a*e,b*c
            dr+=ac-be; di+=ae+bc
            er+=ac+be; ei+=bc-ae
            sr+=dr*dr-di*di; si+=2*dr*di; sa+=er*er+ei*ei
            if i<4:
                fr[i]+=mult*sr; fi[i]+=mult*si; fa[i]+=mult*sa
    for j in range(4):
        a,b = e1[j]
        er,ei = a*a-b*b-fr[j],2*a*b-fi[j]  # 2 D^4 e2(H^2)
        eb = tau[j]**2-fa[j]                # 2 D^4 e2(HH*)
        assert eb>=0 and tau[j]>0
        yield a,b,er,ei,tau[j],eb

def run(m):
    h=m**3; n=h*h; k=2*h; L=12*h
    assert 3<=m<=24 and 2*14**(R+1)*2**75 < factorial(R+1)
    data=taylor_data(m)
    acc=[iv.mpf(0) for _ in range(4)]
    for ell in range(41):
        theta=2*iv.pi*ell/L
        sh=iv.sin(theta/2)
        absbound=iv.exp(-n*sh**2)  # (2.9), without common normalization
        trivial=iv.mpf([-absbound.b,absbound.b])
        if ell>=24:
            vals=[trivial]*4
        else:
            u=iv.mpc(h*(iv.cos(theta/2)-1),h*sh)
            weight=iv.exp(iv.mpc(-2*n*sh**2,n*(iv.sin(theta)-theta)))
            x,y=hankel_digits(data,u,ell)
            vals=[]
            for a,b,er,ei,t,eb in moments(x,y):
                if t>=D**2:
                    vals.append(trivial)
                    continue
                re=1-iv.mpf(a)/D**2+iv.mpf(er)/(2*D**4)
                im=-iv.mpf(b)/D**2+iv.mpf(ei)/(2*D**4)
                center=weight.real*re-weight.imag*im
                # For B=HH*, Newton gives e3(B)<=e2(B)^2/tr(B).
                # Since tr(B)<1, the sum from degree 3 is <2e3(B).
                # |tr(wedge^r(H^2))|<=||wedge^r H||_HS^2=e_r(B).
                tail=iv.mpf(eb**2)/(2*t*D**6)
                # Retained J_s errors are <2^-68: |2u|<14, so
                # derivative-digit errors sum to <=(R+2)e^14/D,
                # scalar digit rounding adds <5(R+1)/D; Taylor tail
                # <=2*14^(R+1)/(R+1)!. Past top=2h+27m, the
                # radius-exp(2/m) Bessel contour gives a bound
                # exp(3+49/(2m^2)-54-2r/m) < 2^-68 exp(-2r/m)
                # at top+r. Thus the HS error is <2^-53 (L_H<=650,
                # and the squared tail weight sum is <2m L_H+2m^2).
                # (2.3) bounds the resulting determinant error by 30*2^-53.
                radius=abs(weight)*(tail+iv.mpf(30)/2**53)
                val=center+iv.mpf([-radius.b,radius.b])
                lower=max(val.a,trivial.a); upper=min(val.b,trivial.b)
                assert lower<=upper
                vals.append(iv.mpf([lower,upper]))
        for j in range(4):
            acc[j]+=(2 if ell else 1)*vals[j]

    # Normalization n! e^n/(L n^n) from the rational Stirling bounds.
    norm=iv.sqrt(2*iv.pi*n)/L*iv.exp(iv.mpf([1,1])/iv.mpf([12*n,12*n+1]))
    # Each first alias ratio is <=exp(-L(L-1)/(2(n+L)))<2^-69;
    # all further blocks decrease at least geometrically.  For omitted
    # arcs use exp(-ell^2/36) from (2.9), summed for |ell|>40.
    assert L*(L-1)>2*(n+L)*48
    outer=4*iv.exp(-iv.mpf(41**2)/36)
    A=[norm*(v+iv.mpf([-outer.b,outer.b]))+iv.mpf([-iv.mpf(1)/2**67,0])
       for v in acc]
    p=[b-a for a,b in zip(A,A[1:])]
    assert all(v.a>0 for v in p)
    gap=p[1]**2-p[0]*p[2]
    def bounds(z):
        q=S*z
        return int(q.a)-1,int(q.b)+1
    scaled=bounds(m**4*gap)
    if m==3:
        assert scaled[0]*1000 <= 5113514135491 < scaled[1]*1000
    print((m,n,k),"m^4 G/(n!)^2",scaled,"relative gap",bounds(gap/p[1]**2),
          "three scaled masses", [bounds(m*v) for v in p],
          "(all endpoints in units of 10^-12)",flush=True)

start=monotonic()
for m in (3,18,20,13,15,17,19,4,8,12,16,24):
    run(m)
    print("elapsed", round(monotonic()-start,1),flush=True)
    if monotonic()-start>190:
        break
```
