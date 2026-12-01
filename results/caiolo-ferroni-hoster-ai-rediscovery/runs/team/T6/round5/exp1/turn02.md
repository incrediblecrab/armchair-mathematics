```python
from math import comb, gcd
from functools import reduce
from fractions import Fraction

cases = [(4,5), (4,7), (5,7), (4,11), (5,11)]
N = max(k*q for k,q in cases)
C = [[comb(a,b) for b in range(a+1)] for a in range(N+1)]
A = [[1]]
for r in range(1,N-2):
    row = [0]*r
    for j,c in enumerate(A[-1]):
        row[j] += (j+1)*c
        if j+1 < r:
            row[j+1] += (r-1-j)*c
    A.append(row)

def uniform(n):
    r = n-3
    h = [C[n-1][r-1]] + [0]*(r-1)
    for j in range(r-1):
        w = C[n][j]*C[n-j-1][r-j-1]
        for t,c in enumerate(A[j]):
            for d in range(1,r-j):
                h[t+d] += w*c
    return h

def one_line(n,m):
    def rank(a,b):
        u,v = m-a,n-m-b
        return a+b-3+min(u+v,2 if v==0 else 3)
    flats = []
    for a in range(m+1):
        for b in range(n-m+1):
            R = rank(a,b)
            if (a<m and rank(a+1,b)==R) or (b<n-m and rank(a,b+1)==R):
                continue
            if a+b==0:
                flats.append((0,0,0,[1]))
                continue
            top = a+b==n
            delta = [0]*(R+2)
            if top:
                h = [0]*(R+1)
            for c,d,s,f in flats:
                if c>a or d>b:
                    continue
                gap = R-s
                assert gap>0
                w = C[a][c]*C[b][d]*(1 if gap%2 else -1)
                for j,v in enumerate(f):
                    z = w*v
                    delta[j] += z
                    delta[j+gap+1] -= z
                    if top:
                        h[j+gap] -= z
            f,acc = [],0
            for z in delta[:-1]:
                acc += z
                f.append(acc)
            assert f==f[::-1] and acc+delta[-1]==0
            if top:
                h = [x+y for x,y in zip(h,f)]
                assert h[-1]==0 and h[:-1]==h[:-1][::-1]
                return h[:-1]
            flats.append((a,b,R,f))
    raise AssertionError("no top flat")

def gamma(h):
    d = len(h)-1
    v,out = h[:],[]
    for j in range(d//2+1):
        c = v[j]
        out.append(c)
        for t,b in enumerate(C[d-2*j]):
            v[j+t] -= c*b
    assert not any(v)
    return out

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    a = reduce(gcd,p,0)
    return [v//a for v in p]

def rem(p,q):
    p = primitive(p[:])
    while len(p)>=len(q):
        s = len(p)-len(q)
        d = gcd(p[-1],q[-1])
        a,b = abs(q[-1])//d,(p[-1]//d)*(1 if q[-1]>0 else -1)
        p = [a*v for v in p]
        for j,c in enumerate(q):
            p[s+j] -= b*c
        p = primitive(p)
    return p

def sequence(p,q):
    a,b = primitive(p[:]),primitive(q[:])
    out = [a]
    while b:
        out.append(b)
        a,b = b,[-c for c in rem(a,b)]
    return out

def oriented(E,p):
    seq = sequence(E,rem(p,E))
    return len(seq)==len(E) and all(len(s)==len(E)-j and s[-1]>0
                                    for j,s in enumerate(seq))

def sturm(p):
    seq = sequence(p,[j*p[j] for j in range(1,len(p))])
    def variations(v):
        s = [x>0 for x in v if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    a = variations([s[-1]*(-1)**(len(s)-1) for s in seq])
    b = variations([s[0] for s in seq])
    return a-b,len(p)-len(seq[-1])

BITS = 256
def isolate(E,r):
    g = len(E)-1
    coef = [((-1)**j*E[j]) << (BITS*(g-j)) for j in range(g,-1,-1)]
    def val(t):
        v = coef[0]
        for c in coef[1:]:
            v = v*t+c
        return v
    prev,sgn = 0,1
    brackets = []
    for e in range(-r-10,16):
        for mant in range(16,32):
            t = mant << (BITS+e-4)
            v = val(t)
            if v==0:
                brackets.append((t,t))
            elif sgn and (v>0)!=(sgn>0):
                L,U = prev,t
                while U-L>1:
                    mid = (L+U)//2
                    f = val(mid)
                    if f==0:
                        L=U=mid
                        break
                    if (f>0)==(sgn>0):
                        L=mid
                    else:
                        U=mid
                brackets.append((L,U))
            prev,sgn = t,v
        if len(brackets)==g:
            break
    assert len(brackets)==g and all(a[1]<b[0] for a,b in zip(brackets,brackets[1:]))
    return brackets

def run(k,q):
    n,r = k*q,k*q-3
    h0,hq,hk = (one_line(n,m) for m in (0,q,k))
    assert h0==uniform(n)
    u = gamma(h0)
    v = [a-b for a,b in zip(gamma(hq),u)]
    w = [a-b for a,b in zip(gamma(hk),u)]
    assert (v[0],w[0])==(-comb(q,3),-comb(k,3))
    def pencil(i,j):
        return [a+i*b+j*c for a,b,c in zip(u,v,w)]
    corners = {(i,j):pencil(i,j) for i in (0,k) for j in (0,q*q)}
    E = gamma(A[r])
    g = len(E)-1
    boxes = isolate(E,r)
    ratio,fail,dirs = [],[],[[],[]]
    for ell,(L,U) in enumerate(boxes,1):
        lo = [(L**j) << (BITS*(g-j)) for j in range(g+1)]
        hi = [(U**j) << (BITS*(g-j)) for j in range(g+1)]
        def bound(p):
            a=b=0
            for j,c in enumerate(p):
                s = c*(-1)**(ell-1+j)
                a += s*(lo[j] if s>=0 else hi[j])
                b += s*(hi[j] if s>=0 else lo[j])
            return a,b
        ul,uh = bound(u)
        assert ul>0
        for direction,p in zip(dirs,(v,w)):
            l,h = bound(p)
            direction.append("-" if h<0 else "+" if l>0 else "?")
        for ij,p in corners.items():
            l,h = bound(p)
            if l<=0:
                fail.append((ij,ell,"negative" if h<0 else "unresolved"))
            else:
                ratio.append((Fraction(l,uh),Fraction(h,ul),ij,ell))
    cert = [p[-1]>0 and oriented(E,p) for p in corners.values()]
    print("k,q,n,g",k,q,n,g,"corner Euclidean certificates",cert,
          "corner separator failures",fail,flush=True)
    print("signed correction directions q,k",*map("".join,dirs))
    print("minimum constant and leading coefficients",
          min(p[0] for p in corners.values()),min(p[-1] for p in corners.values()))
    if not fail and all(cert):
        ml,mh = min(t[0] for t in ratio),min(t[1] for t in ratio)
        floorlo,floorhi = (10**9*ml).__floor__(),(10**9*mh).__floor__()
        loc = [(ij,ell) for l,h,ij,ell in ratio if l<=mh]
        # Independent exact lower bound on the worst normalized margin.
        full = corners[k,q*q]
        thresh = [10**9*a-floorlo*b for a,b in zip(full,u)]
        print("floor(10^9 * minimum corner/uniform ratio) lower,upper",
              floorlo,floorhi,"minimizer candidates",loc,
              "full-corner lower-bound Euclidean certificate",oriented(E,thresh))
        print("certified integer pairs",(k+1)*(q*q+1),flush=True)
        return
    for i in range(k+1):
        for j in range(q*q+1):
            p = primitive(pencil(i,j))
            neg,sq = sturm(p)
            if neg<sq:
                H = [a+i*(b-a)+j*(c-a) for a,b,c in zip(h0,hq,hk)]
                print("HIT k,q,i,j",k,q,i,j,"H ascending",H,
                      "negative count,square-free degree",sturm(H),flush=True)
                return
    print("integer Sturm exclusions",(k+1)*(q*q+1),flush=True)

for k,q in cases:
    run(k,q)
```
