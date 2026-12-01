```python
from math import comb, factorial
from time import monotonic
from fractions import Fraction
from collections import Counter

def endpoints(r,p):
    q = [[1]]
    for j in range(1,r+1):
        a = q[-1]
        q.append([1]+[a[i-1]+p**i*a[i] for i in range(1,j)]+[1])
    def g(h):
        rows = [[1]]
        for j in range(1,r+1):
            top = int(j==r)
            v = [0]*(j+1-top)
            for i,u in enumerate(rows):
                d = j-i
                m = 1 if top else (q[r-i][d] if i else sum(c*q[a][j] for a,c in
                    ((r,1),(r-1,h-p-1),(r-2,p-h)) if j<=a))
                if d%2==0: m = -m
                w,s = d+1-top,0
                for k in range(len(v)):
                    if k<len(u): s += u[k]
                    if 0<=k-w<len(u): s -= u[k-w]
                    v[k] += m*s
            if not top: rows.append(v)
        assert v==v[::-1]
        z = []
        for j in range((r-1)//2+1):
            z.append(v[j]-sum(b*comb(r-1-2*i,j-i) for i,b in enumerate(z)))
        return z
    a = g(2)
    return a, g(p) if p!=2 else a

def variations(row):
    last = v = 0
    for a in row:
        if a:
            s = 1 if a>0 else -1
            v += (last==-s)
            last = s
    return v

def isolate(g,bits):
    # Bernstein subdivision of G(-x) on [0,U]; integer grid denotes x*2^bits.
    # U>2 max(g_i/g_{i+1}) gives strict leading-term domination beyond U.
    d = len(g)-1
    assert min(g)>0
    k = 1+max((a+b-1)//b for a,b in zip(g,g[1:])).bit_length()
    f = [a*(-1)**i for i,a in enumerate(g)]
    c = [(a*factorial(d)//comb(d,i))<<(i*k) for i,a in enumerate(f)]
    B = [sum(comb(j,i)*c[i] for i in range(j+1)) for j in range(d+1)]
    def val(t):
        # sign at t/2^bits
        a = f[-1]
        for j in range(1,d+1):
            a = a*t+(f[d-j]<<(bits*j))
        return (a>0)-(a<0)
    roots, amb = [], []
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
        if hi-lo<=1:
            amb.append((lo,hi,v))
            return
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
    walk(B,0,1<<(bits+k))
    return roots,amb

def check(r,p,a,b,bits=12):
    d=len(a)-1
    A,aa=isolate(a,bits)
    B,bb=(A,aa) if a is b else isolate(b,bits)
    if aa or bb:
        if bits<60: return check(r,p,a,b,bits+16)
        return ("resolution",aa,bb)
    if len(A)!=d or len(B)!=d:
        return ("endpoint hit",2 if len(A)!=d else p,len(A),len(B),d)
    gaps=[min(A[i+1][0],B[i+1][0])-max(A[i][1],B[i][1]) for i in range(d-1)]
    if min(gaps)<=0:
        if min(gaps)>=-2 and bits<60: return check(r,p,a,b,bits+16)
        i=gaps.index(min(gaps))
        return ("overlap fails",i,Fraction(gaps[i],1<<bits),A[i:i+2],B[i:i+2],bits)
    return ("certified",Fraction(min(gaps),1<<bits))

assert endpoints(6,2)[0]==[9765,81252,78335]
primes=[2,3,5,7,11,17,31,61,97,257,1009]
ranks=list(range(8,25))+[28,32,40]
blocks=[[(r,p) for r in ranks for p in primes],
        [(r,p) for r in (25,26,27,29,30,31,36,48,56,64) for p in (2,7,31,257,1009)],
        [(r,p) for r in (8,12,16,24,32,48,64) for p in (65537,1000000007)]]
start=monotonic()
for ib,block in enumerate(blocks):
    status=Counter()
    narrow=None
    for r,p in block:
        if monotonic()-start>235: break
        a,b=endpoints(r,p)
        res=check(r,p,a,b)
        status[res[0]]+=1
        if res[0]=="certified":
            if narrow is None or res[1]<narrow[0]: narrow=(res[1],r,p)
            continue
        print("exception",r,p,res,flush=True)
        if res[0]=="endpoint hit":
            h=res[1]
            print("COUNTEREXAMPLE candidate r=n,p,h:",r,p,h,"gamma ascending:",a if h==2 else b,flush=True)
            raise SystemExit
        if res[0]=="overlap fails":
            for h in sorted({i for i in (3,4,5,p//2,p-1,*range(2,min(p,101)+1)) if 2<i<p}):
                g=[((p-h)*x+(h-2)*y)//(p-2) for x,y in zip(a,b)]
                roots,amb=isolate(g,20)
                if not amb and len(roots)!=len(g)-1:
                    print("COUNTEREXAMPLE r=n,p,h, degree, exact negative roots with multiplicity:",
                          r,p,h,len(g)-1,len(roots),"gamma ascending:",g,flush=True)
                    raise SystemExit
    print("block",ib,"statuses",dict(status),"smallest certified common gap lower bound, r,p:",narrow,
          "seconds",round(monotonic()-start,1),flush=True)
```
