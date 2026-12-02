```python
from math import comb, factorial, gcd, prod
from operator import mul
from time import monotonic

# Block the final coefficient extraction: within each block the integer
# weights have a large common factor, which need only be multiplied once.
M = range(36, 73)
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
r0 = min(c[4] for c in cases)
r1 = max(c[5] for c in cases)
T = [0]*(r1+1)
B = [(0,0,0)]*(r1+1)
C = B.copy()
F, FF = [1]+[0]*N, [0]*(N+1)
V = [0]*(N+2)
summary = []
start = monotonic()

def solve(l,r2,u,v,z):
    a = ((l*l-2*r2)*u+2*l*v+2*z)//(l*(l*l-4*r2))
    b = (l*a-u)//2
    return a,b,l*b-r2*a-v

def trim(a):
    e = max(0,min(max(abs(v),abs(u)).bit_length() for v,u in a)-320)
    return [(v>>e,-((-u)>>e)) for v,u in a]

def finish(case):
    m,n,k,R,lo,hi,w,tr,pa = case
    assert w == 1
    a = []
    for h in range(1,len(tr)):
        A, p = tr[h-1]-tr[h], pa[h-1]-pa[h]
        assert A>0 and p>=0 and p%2==0
        a.append((max(0,A-p//2),A))
    a = trim(a)
    crossed, center, entries = {}, [], 0
    for j in range(R+1):
        c = R-j
        bad = [k+h-c for h,(v,u) in enumerate(a) if v<=0]
        if bad:
            print("UNRESOLVED",m,j,bad,flush=True)
            return
        entries += len(a)
        for h in range(1,len(a)-1):
            v,u = a[h]
            if 8*a[h-1][1]*a[h+1][1] <= 3*v*v:
                crossed.setdefault(k+h-c,j)
        if c:
            v,u = a[c]
            center.append((a[c-1][0]*a[c+1][0],u*u,
                           a[c-1][1]*a[c+1][1],v*v))
            a = trim([(v*v-a[h-1][1]*a[h+1][1],u*u-a[h-1][0]*a[h+1][0])
                      for h,(v,u) in enumerate(a) if 0<h<len(a)-1])
    j = crossed[k]
    # Compare rational endpoints directly; decimal display bins can coincide
    # at deep layers even when the underlying intervals are strictly ordered.
    decreasing = all(p[0]*q[3] > q[2]*p[1] for p,q in zip(center,center[1:]))
    assert all(8*l>3*d for l,d,_,_ in center[:j])
    assert sorted(crossed)==list(range(min(crossed),max(crossed)+1))
    dec = lambda q:(10**12*q[0]//q[1],-((-10**12*q[2])//q[3]))
    l,u = dec(center[j])
    summary.append((entries,len(crossed),j,decreasing))
    print("m k R excludedOffsets j q0floor qBeforeFloor qCrossBounds (*1e12) decreasing seconds:",
          m,k,R,(min(crossed)-k,max(crossed)-k),j,dec(center[0])[0],
          dec(center[j-1])[0],(l,u),decreasing,int(monotonic()-start),flush=True)

for left in range(1,N+1,16):
    right = min(left+15,N)
    tc = [[] for _ in T]
    qc = [[] for _ in T]
    for s in range(left,right+1):
        ss,l = s*s,2*s
        top = min(s-1,r1+N-s)
        V = [2*(V[1]-V[0])+F[0]] + [
            V[r-1]-2*V[r]+V[r+1]+F[r] for r in range(1,top+1)
        ] + [0]*(N-top+1)
        for r in range(r0,r1+1):
            square = 0
            if s>r:
                r2 = r*r
                T[r] = (1 if s==r+1 else
                        -T[r]*(l-2)*(l-3)//((s-1-r)*(s-1+r)))
                if s>2*r:
                    f = F[r]
                    b0,b1,_ = B[r]
                    c0,c1,_ = C[r]
                    square = 2*(b0+s*c0)//s
                    f1 = (s-1)*f//2
                    f2 = (((s-1)**2-r2)*f+4*(s-1)**2*FF[r])//3
                    b = B[r] = solve(l,r2,4*ss*f,4*ss*(f1-b0),4*ss*(f2-2*b1))
                    C[r] = solve(l,r2,b[0],b[1]-4*ss*c0,b[2]-8*ss*c1)
            tc[r].append(T[r])
            qc[r].append(square-T[r]+V[r])
        if s<N:
            for r in range(min((s-1)//2,r1+N-s)+1):
                r2 = r*r
                FF[r] = (-2*s*(l-1)*(5*s*(s-1)+2-8*r2)*F[r]
                         -64*s*(s-1)**3*FF[r])//((ss-r2)*(ss-4*r2))
            if s%2==0 and s//2<=r1+N-s:
                FF[s//2] = comb(s,s//2)**2
            F,FF = FF,F
    for case in cases:
        m,n,k,R,lo,hi,w,tr,pa = case
        if n<left:
            continue
        e = min(n,right)
        w0 = w*(n-left+1)//left**2
        g = gcd(w0,prod(range(left+1,e+1))**2)
        factor = w0//g
        ws = [g]
        for s in range(left,e):
            ws.append(ws[-1]*(n-s)//(s+1)**2)
        case[6] = factor*ws[-1]
        for r in range(lo,hi+1):
            tr[r-lo] += factor*sum(map(mul,ws,tc[r]))
            pa[r-lo] += factor*sum(map(mul,ws,qc[r]))
        if n==e:
            finish(case)
print("rows, positive entries, excluded sites, all decreasing:",
      len(summary),sum(x[0] for x in summary),sum(x[1] for x in summary),
      all(x[3] for x in summary))
```
