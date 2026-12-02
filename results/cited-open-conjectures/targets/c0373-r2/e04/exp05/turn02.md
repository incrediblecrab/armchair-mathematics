```python
from math import comb, factorial
from time import monotonic

def screen(m):
    n = m*m
    d = 0
    while (d+1)**6 <= m**5:
        d += 1
    k = 2*m+d
    R = (n-1).bit_length()
    rs = range(k-R-1, k+R+1)
    w = factorial(n)
    trace = {r: 0 for r in rs}
    pairs2 = trace.copy()
    T = trace.copy()
    B = {r: (0,0,0) for r in rs}
    C = B.copy()
    F, FF = [1]+[0]*n, [0]*(n+1)
    V = [0]*(n+2)

    # Solve (l - D) on the three products y^2, y*Dy, (Dy)^2,
    # retaining the constant part of D^2 y=(r^2-4t)y; D=2t*d/dt.
    def solve(l,r2,u,v,z):
        a = ((l*l-2*r2)*u+2*l*v+2*z)//(l*(l*l-4*r2))
        b = (l*a-u)//2
        return a,b,l*b-r2*a-v

    for s in range(1,n+1):
        ss, l = s*s, 2*s
        w = w*(n-s+1)//ss
        V = [2*(V[1]-V[0])+F[0]] + [
            V[r-1]-2*V[r]+V[r+1]+F[r] for r in range(1,s)
        ] + [0]*(n+2-s)
        for r in rs:
            if s<=r:
                continue
            r2 = r*r
            t = T[r] = (1 if s==r+1 else
                -T[r]*(l-2)*(l-3)//((s-1-r)*(s-1+r)))
            square = 0
            if s>2*r:
                # F and FF are the previous two scaled coefficients of y^4,
                # y=J_r(2 sqrt(t)). D^2 T_r=4t*y^2.
                f = F[r]
                f1 = (s-1)*f//2
                f2 = (((s-1)**2-r2)*f+4*(s-1)**2*FF[r])//3
                b0,b1,_ = B[r]
                c0,c1,_ = C[r]
                square = 2*(b0+s*c0)//s
                b = B[r] = solve(l,r2,4*ss*f,4*ss*(f1-b0),4*ss*(f2-2*b1))
                C[r] = solve(l,r2,b[0],b[1]-4*ss*c0,b[2]-8*ss*c1)
            if s in (2*r+2,2*r+5,3*r+1):
                direct = sum(comb(s,h)**2*comb(2*h-2,h-r-1)*
                             comb(2*(s-h)-2,s-h-r-1) for h in range(r+1,s-r))
                assert square == (-1)**s*direct, (r,s,square)
            trace[r] += w*t
            pairs2[r] += w*(square-t+V[r])
        # Symmetric fourth power of the Bessel equation, scaled by (s!)^2.
        if s<n:
            for r in range((s+1)//2):
                r2 = r*r
                FF[r] = (-2*s*(l-1)*(5*s*(s-1)+2-8*r2)*F[r]
                         -64*s*(s-1)**3*FF[r])//((ss-r2)*(ss-4*r2))
            if s%2==0:
                FF[s//2] = comb(s,s//2)**2
            F,FF = FF,F

    a = []
    for i in range(k-R,k+R+1):
        A = trace[i-1]-trace[i]
        p2 = pairs2[i-1]-pairs2[i]
        assert A>0 and p2>=0 and p2%2==0
        a.append((max(0,A-p2//2),A))
    print("m,n,k,R",m,n,k,R,"input relative widths, ceilings *10^15 (left,center,right)",
          [((u-v)*10**15+u-1)//u for v,u in (a[0],a[R],a[-1])],flush=True)

    def trim(a):
        shift = max(0,min(max(abs(v),abs(u)).bit_length() for v,u in a)-256)
        return [(v>>shift,-((-u)>>shift)) for v,u in a]
    a = trim(a)
    for j in range(R+1):
        c = len(a)//2
        bad = [k+i-c for i,(v,u) in enumerate(a) if v<=0]
        if bad:
            print("first unresolved layer",j,"sites",bad,flush=True)
        if c and all(v>0 for v,u in a[c-1:c+2]):
            v,u = a[c]
            qlo = 10**12*a[c-1][0]*a[c+1][0]//u**2
            qhi = -((-10**12*a[c-1][1]*a[c+1][1])//v**2)
            print("depth",j,"central 10^12*q enclosed",qlo,qhi,flush=True)
        if bad or not c:
            if not bad:
                print("all", (R+1)**2,"stencil entries strictly positive",flush=True)
            break
        a = trim([(v*v-a[i-1][1]*a[i+1][1],u*u-a[i-1][0]*a[i+1][0])
                  for i,(v,u) in enumerate(a) if 0<i<len(a)-1])

start = monotonic()
for m in (36,40,48,54,64):
    if (monotonic()-start)*(m/36)**1.5 > 180:
        break
    screen(m)
    print("elapsed seconds",int(monotonic()-start),flush=True)
```
