```python
from math import comb, factorial
from fractions import Fraction
from time import monotonic

def endpoints(r,p):
    q = [[1]]
    for j in range(1,r+1):
        a = q[-1]
        q.append([1]+[a[i-1]+p**i*a[i] for i in range(1,j)]+[1])
    def gamma(h):
        rows = [[1]]
        for j in range(1,r+1):
            top = int(j==r)
            v = [0]*(j+1-top)
            for i,u in enumerate(rows):
                d = j-i
                m = (1 if top else q[r-i][d] if i else
                     sum(c*q[a][j] for a,c in ((r,1),(r-1,h-p-1),(r-2,p-h)) if j<=a))
                if not d%2: m = -m
                w,s = d+1-top,0
                for k in range(len(v)):
                    if k<len(u): s += u[k]
                    if 0<=k-w<len(u): s -= u[k-w]
                    v[k] += m*s
            if not top: rows.append(v)
        assert v==v[::-1]
        g = []
        for j in range((r-1)//2+1):
            g.append(v[j]-sum(b*comb(r-1-2*i,j-i) for i,b in enumerate(g)))
        return g
    a = gamma(2)
    return a, gamma(p) if p!=2 else a

def variations(b):
    last = v = 0
    for a in b:
        if a:
            s = 1 if a>0 else -1
            v += (last==-s)
            last = s
    return v

def isolate(g,bits):
    # Bernstein coefficients on [0,2^k], up to a common positive factor.
    d = len(g)-1
    assert min(g)>0
    k = 1+max((a+b-1)//b for a,b in zip(g,g[1:])).bit_length()
    f = [a*(-1)**i for i,a in enumerate(g)]
    c = [(a*(factorial(d)//comb(d,i)))<<(i*k) for i,a in enumerate(f)]
    b = [sum(comb(j,i)*c[i] for i in range(j+1)) for j in range(d+1)]
    def val(t):
        a = f[-1]
        for j in range(1,d+1):
            a = a*t+(f[d-j]<<(bits*j))
        return (a>0)-(a<0)
    roots = []
    def walk(b,lo,hi):
        v = variations(b)
        if not v: return
        if v==1:
            left = next(1 if a>0 else -1 for a in b if a)
            while hi-lo>1:
                mid = (lo+hi)//2
                s = val(mid)
                if not s:
                    lo=hi=mid
                    break
                if s==left: lo=mid
                else: hi=mid
            roots.append((lo,hi))
            return
        if hi-lo<=1: raise ArithmeticError("increase grid precision")
        l,rr = [],[]
        for j in range(d+1):
            l.append(b[0]<<(d-j))
            rr.append(b[-1]<<(d-j))
            b = [x+y for x,y in zip(b,b[1:])]
        mid = (lo+hi)//2
        walk(l,lo,mid)
        if not l[-1]:
            mult = next(j for j,a in enumerate(reversed(l)) if a)
            roots.extend([(mid,mid)]*mult)
        walk(rr[::-1],mid,hi)
    walk(b,0,1<<(bits+k))
    return roots

def check(r,p):
    a,b = endpoints(r,p)
    d = len(a)-1
    for bits in (12,28,60):
        try:
            A = isolate(a,bits)
            B = A if b is a else isolate(b,bits)
        except ArithmeticError:
            continue
        if len(A)<d or len(B)<d:
            h,roots,g = (2,A,a) if len(A)<d else (p,B,b)
            print("HIT r=n,p,h:",r,p,h,"deg, exact number of negative roots:",d,len(roots),
                  "gamma ascending:",g,flush=True)
            raise SystemExit
        gaps = [min(A[i+1][0],B[i+1][0])-max(A[i][1],B[i][1]) for i in range(d-1)]
        if min(gaps)>0:
            return Fraction(min(gaps),1<<bits)
        if min(gaps)<-2:
            print("NO COMMON INTERLACER",r,p,"smallest gap",Fraction(min(gaps),1<<bits),flush=True)
            for h in range(3,min(1024,p)):
                g = [((p-h)*x+(h-2)*y)//(p-2) for x,y in zip(a,b)]
                try: roots = isolate(g,28)
                except ArithmeticError: continue
                if len(roots)<d:
                    print("HIT r=n,p,h:",r,p,h,"deg, exact number of negative roots:",d,len(roots),
                          "gamma ascending:",g,flush=True)
                    raise SystemExit
            return None
    return None

assert endpoints(6,2)[0] == [9765,81252,78335]
primes = [2,3,5,7,11,17,31,61,97,257,1009]
ranks = list(range(8,25))+[28,32,40]
blocks = [[(r,p) for r in ranks for p in primes],
          [(r,p) for r in (25,26,27,29,30,31,36,48,56,64) for p in (2,7,31,257,1009)],
          [(r,p) for r in (8,12,16,24,32,48,64) for p in (65537,1000000007)]]
start = monotonic()
for ib,block in enumerate(blocks):
    gaps,unknown = [],[]
    for r,p in block:
        if monotonic()-start>210: break
        gap = check(r,p)
        if gap is None: unknown.append((r,p))
        else: gaps.append((gap,r,p))
    print("block",ib,"certified",len(gaps),"of",len(block),"unresolved tested cases",unknown,
          "smallest exact gap bound and location",min(gaps,default=None),flush=True)
```
