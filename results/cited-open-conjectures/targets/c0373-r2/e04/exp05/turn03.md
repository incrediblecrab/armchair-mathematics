```python
from math import comb, factorial
from time import monotonic

# Share the Bessel coefficients across consecutive m. Only the final
# de-Poissonization weights depend on which square n is being tested.
M = range(36, 65)
N = max(M)**2
cases = []
for m in M:
    n = m*m
    d = 0
    while (d+1)**6 <= m**5:
        d += 1
    k = 2*m+d
    R = (n-1).bit_length()
    lo, hi = k-R-1, k+R
    cases.append([m,n,k,R,lo,hi,factorial(n),[0]*(hi-lo+1),[0]*(hi-lo+1)])

def solve(l,r2,u,v,z):
    a = ((l*l-2*r2)*u+2*l*v+2*z)//(l*(l*l-4*r2))
    b = (l*a-u)//2
    return a,b,l*b-r2*a-v

def finish(case):
    m,n,k,R,lo,hi,w,tr,pa = case
    assert w == 1
    a = []
    for h in range(1,len(tr)):
        A, p = tr[h-1]-tr[h], pa[h-1]-pa[h]
        assert A>0 and p>=0 and p%2==0
        a.append((max(0,A-p//2),A))
    def trim(a):
        e = max(0,min(max(abs(v),abs(u)).bit_length() for v,u in a)-320)
        return [(v>>e,-((-u)>>e)) for v,u in a]
    a = trim(a)
    crossed = {}
    center = []
    entries = 0
    for j in range(R+1):
        c = R-j
        for h,(v,u) in enumerate(a):
            if v<=0:
                print("UNRESOLVED",m,j,k+h-c,flush=True)
                return
        entries += len(a)
        for h in range(1,len(a)-1):
            v,u = a[h]
            if 8*a[h-1][1]*a[h+1][1] <= 3*v*v:
                crossed.setdefault(k+h-c,j)
        if c:
            v,u = a[c]
            center.append((10**12*a[c-1][0]*a[c+1][0]//u**2,
                           -((-10**12*a[c-1][1]*a[c+1][1])//v**2)))
        a = trim([(v*v-a[h-1][1]*a[h+1][1],u*u-a[h-1][0]*a[h+1][0])
                  for h,(v,u) in enumerate(a) if 0<h<len(a)-1]) if c else []
    j = crossed[k]
    assert all(8*l>3*10**12 for l,u in center[:j])
    assert all(center[h][1]<center[h-1][0] for h in range(1,len(center)))
    assert sorted(crossed)==list(range(min(crossed),max(crossed)+1))
    print("m,k,entries,excluded-range,j,q0lo,qBeforeLo,qCrossLo,qCrossHi:",
          m,k,entries,(min(crossed),max(crossed)),j,center[0][0],
          center[j-1][0],*center[j],"elapsed",int(monotonic()-start),flush=True)

start = monotonic()
r0,r1 = min(c[4] for c in cases),max(c[5] for c in cases)
T = [0]*(r1+1)
B = [(0,0,0)]*(r1+1)
C = B.copy()
Q = T.copy()
F, FF = [1]+[0]*N, [0]*(N+1)
V = [0]*(N+2)
for s in range(1,N+1):
    ss,l = s*s,2*s
    # Values outside this backward dependency cone will never be read.
    top = min(s-1,r1+N-s)
    V = [2*(V[1]-V[0])+F[0]] + [
        V[r-1]-2*V[r]+V[r+1]+F[r] for r in range(1,top+1)
    ] + [0]*(N-top+1)
    for r in range(r0,min(s-1,r1)+1):
        r2 = r*r
        t = T[r] = (1 if s==r+1 else
                    -T[r]*(l-2)*(l-3)//((s-1-r)*(s-1+r)))
        square = 0
        if s>2*r:
            f = F[r]
            b0,b1,_ = B[r]
            c0,c1,_ = C[r]
            square = 2*(b0+s*c0)//s
            f1 = (s-1)*f//2
            f2 = (((s-1)**2-r2)*f+4*(s-1)**2*FF[r])//3
            b = B[r] = solve(l,r2,4*ss*f,4*ss*(f1-b0),4*ss*(f2-2*b1))
            C[r] = solve(l,r2,b[0],b[1]-4*ss*c0,b[2]-8*ss*c1)
        Q[r] = square-t+V[r]
    for case in cases:
        m,n,k,R,lo,hi,w,tr,pa = case
        if s>n:
            continue
        w = case[6] = w*(n-s+1)//ss
        for r in range(lo,min(hi,s-1)+1):
            tr[r-lo] += w*T[r]
            pa[r-lo] += w*Q[r]
        if s==n:
            finish(case)
    if s<N:
        for r in range(min((s-1)//2,r1+N-s)+1):
            r2 = r*r
            FF[r] = (-2*s*(l-1)*(5*s*(s-1)+2-8*r2)*F[r]
                     -64*s*(s-1)**3*FF[r])//((ss-r2)*(ss-4*r2))
        if s%2==0 and s//2<=r1+N-s:
            FF[s//2] = comb(s,s//2)**2
        F,FF = FF,F
```


