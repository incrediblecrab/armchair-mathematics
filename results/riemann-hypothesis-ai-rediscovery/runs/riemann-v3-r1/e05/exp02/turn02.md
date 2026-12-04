```python
from fractions import Fraction
from math import factorial, log, pi
from cmath import exp
from mpmath import iv

iv.dps = 28
B = [Fraction(x) / factorial(2*j) for j,x in enumerate(
    ["1/6","-1/30","1/42","-1/30","5/66","-691/2730","7/6",
     "-3617/510","43867/798","-174611/330"],1)]
BI = [iv.mpf(q.numerator)/q.denominator for q in B]
BF = list(map(float,B))

def jet(s,a,J,rig):
    # Euler-Maclaurin at x=12+a, through B20, and s derivatives through J.
    lg, ex, co = (iv.log,iv.exp,BI) if rig else (log,exp,BF)
    x = a+12
    ix = 1/x
    p, d, dd = co[-1], 0, 0
    for j in range(18,-1,-1):
        t = (s+j)*ix
        if J == 2: dd = dd*t + 2*d*ix
        d = d*t + p*ix
        p = t*p + (co[(j-1)//2] if j%2 else 0)
    y = 1/(s-1)
    p = p + y*x + 0.5
    d = d-y*y*x
    if J == 2: dd = dd+2*y*y*y*x
    L = lg(x)
    w = ex(-s*L)
    v, dv = w*p, w*(d-p*L)
    d2 = w*(dd-2*d*L+p*L*L) if J == 2 else 0
    for n in range(12):
        L = lg(a+n)
        w = ex(-s*L)
        v = v+w
        dv = dv-w*L
        if J == 2: d2 = d2+w*L*L
    return v,dv,d2

# For -1 <= Re(z) <= 3, |Im(z)| <= 27, |(z)_20| <= 35^20.
# Integrate the periodic Bernoulli remainder using 2*zeta(20)<4.
E = iv.mpf(4*35**20)/(18*6**20*12**18)
# Cauchy on radius 1/2 bounds the first and second remainder derivatives
# by 2E and 8E respectively.
D = 1024
step = 1/D
r = 24/D
r0 = 1/8192
rnd = lambda x: round(x*2**36)/2**36

for k in (1,2):
    s = 2j*pi*k/log(2)
    prev = None
    worst = [0.0]*3
    for j in range(D//2+1):
        a = 0.5+j/D
        h = step if a < 1 else 0
        if prev is not None: s += step*speed
        for _ in range(3):
            v,d,_ = jet(s,a,1,False)
            s -= v/d
        speed = s*jet(s+1,a,1,False)[0]/jet(s,a,1,False)[1]
        x,y = (0.5 if a == 1 else rnd(s.real)),rnd(s.imag)
        assert -0.25 <= x <= 0.75 and 9 <= y <= 25.125 and r <= 1/16
        c = iv.mpc(x,y)
        Z = iv.mpc([x-r,x+r],[y-r,y+r])
        A = iv.mpf([a,a+h])
        v,d,_ = jet(c,iv.mpf(a),1,True)
        v1,d1,_ = jet(c+1,A,1,True)
        _,_,dd = jet(Z,A,2,True)
        # Freeze the Newton denominator at the exact H_s(c,a).
        # H_a=-s H(s+1,a); H_sa=-H(s+1,a)-s H_s(s+1,a).
        md = abs(d)-2*E
        A1 = abs(v1)+E
        delta = r*(abs(dd)+8*E)+h*(A1+abs(c)*(abs(d1)+2*E))
        gap = md-delta
        base = abs(v)+E
        if not (gap > 0 and base+h*abs(c)*A1 < r*gap and base < r0*gap):
            print("cell failed",k,j,a,"|d| lower",md.a,"variation upper",delta.b,
                  "residual upper",(base+h*abs(c)*A1).b,"r*gap lower",(r*gap).a)
            break
        # The small root disk at this knot lies in the preceding cell disk.
        if prev is None:
            seed = iv.mpc(0,2*k*iv.pi/iv.log(2))
            assert abs(seed-c) < r0
        else:
            assert abs(c-prev)+r0 < r
        ratios = [delta/md,(base+h*abs(c)*A1)/(r*gap),base/(r0*gap)]
        worst = [max(u,float(t.b)) for u,t in zip(worst,ratios)]
        prev = c
        if j in (0,D//4,D//2):
            print("certified knot",k,a,(x,y),"next width",h,flush=True)
    else:
        print("whole branch certified",k,"worst contraction, image test, knot test:",
              worst,"terminal center * 2^36:",int(x*2**36),int(y*2**36),flush=True)
```
