```python
from functools import cache
from math import comb
from time import monotonic
from hashlib import sha256
from collections import defaultdict

start = monotonic()
C = cache(comb)
def stamp(*args):
    print(round(monotonic()-start, 2), *args, flush=True)

@cache
def U(n,e):
    # Unrooted forests with e edges on n labelled ordinary vertices.
    if e == 0:
        return 1
    if e < 0 or e >= n:
        return 0
    return sum(C(n-1,k-1)*(1 if k==1 else k**(k-2))*U(n-k,e-k+1)
               for k in range(1,min(n,e+1)+1))

@cache
def unrestricted(n):
    # (hubs joined by zero spokes?, leaves in spoke blocks, generic edges)
    out = defaultdict(int)
    for t in range(n+1):
        for k in range(n-t+1):
            choose = C(n,t)*C(n-t,k)
            # Forest on k ordinary leaves rooted at the distinguished blocks.
            rooted = 1 if k==0 else t*(t+k)**(k-1)
            # If the two spoke blocks join through generic edges, their tree
            # has weight h*g*(t+k)^k, where h+g=t. Sum h*g over assignments.
            joined = t*(t-1)*2**(t-2)*(t+k)**k if t>=2 else 0
            for b in range(max(1,n-t-k)):
                v = choose*U(n-t-k,b)
                if rooted:
                    out[False,t,k+b] += v*rooted*2**t
                    if t:
                        out[True,t,k+b] += v*rooted
                if joined:
                    out[False,t,k+b+1] += v*joined
    return dict(out)

@cache
def S(n,k):
    if n < 0 or k < 0 or k > n:
        return 0
    if n==0:
        return 1
    return k*S(n-1,k)+S(n-1,k-1)

@cache
def partitions(n,s):
    # Q = K_n minus s disjoint pairs. Mark a surviving missing edge by y;
    # reject an isolated two-vertex block consisting of a missing edge.
    out = defaultdict(int)
    for k in range(1,n+1):
        for a in range(s+1):
            for b in range(s-a+1):
                v = (C(s,a)*C(s-a,b)*(-1)**a
                     *S(n-2*a-2*b,k-a-2*b))
                for i in range(b+1):
                    out[k,i] += v*C(b,i)*(-1)**(b-i)
    assert min(out.values()) >= 0 and out[n,s]==1
    return [(k,i,v) for (k,i),v in out.items() if v]

def accum(diff,p,d,m):
    # Add m*[d+1]_x*p, using first differences.
    for i,a in enumerate(p):
        z=m*a
        diff[i]+=z
        diff[i+d+1]-=z

def finish(diff,r,monomial=False):
    a=[]
    s=0
    for v in diff[:r+1]:
        s+=v
        a.append(s)
    if monomial:
        a[r]+=(-1)**r
        assert a.pop()==0
    return tuple(a)

@cache
def graphic(n,s):
    if n==1:
        return (1,)
    diff=[0]*(n+1)
    for k,i,v in partitions(n,s):
        d=n-k
        if d:
            accum(diff,graphic(k,i),d,v if d%2 else -v)
    H=finish(diff,n-1,True)
    assert H==H[::-1] and min(H)>0
    return H

@cache
def bridge(n,s):
    # Untipped-to-tipped crossing term of (F*^{-1}) H* = (zeta^rev)^sgn.
    diff=[0]*(n+2)
    for k,i,v in partitions(n,s):
        d=n-k+1
        accum(diff,graphic(k,i),d,v if d%2 else -v)
    return finish(diff,n,True)

@cache
def boolean(r):
    if r==0:
        return (1,)
    diff=[0]*(r+2)
    for k in range(r):
        d=r-k
        accum(diff,boolean(k),d,C(r,k)*(1 if d%2 else -1))
    return finish(diff,r)

@cache
def K(t,j):
    # F* of the restriction M(K_{2,t}) direct-sum Boolean(j).
    if t==1:
        return boolean(2+j)
    r=t+j+1
    diff=[0]*(r+2)
    sep=[0]*r
    for h in range(t+1):
        ch=C(t,h)
        for b in range(j+1):
            w=ch*C(j,b)
            sep[h+b]+=w*2**h
            if h and (h,b)!=(t,j):
                d=t+j-h-b
                accum(diff,K(h,b),d,w if d%2 else -w)
    for k,w in enumerate(sep):
        d=r-k
        accum(diff,boolean(k),d,w if d%2 else -w)
    p=finish(diff,r)
    assert p==p[::-1] and min(p)>0
    return p

def generic(n,m):
    full=unrestricted(n)
    isolated=unrestricted(n-2)
    D=C(n,2)
    r=n+2
    rows=defaultdict(lambda:[0]*(r+1))
    for (joined,t,j),v in full.items():
        # Leaf permutation symmetry: each j-edge forest uses j of D pairs.
        good,rem=divmod(v*(D-j),D)
        assert rem==0
        both=isolated.get((joined,t,j),0)
        assert 0<=both<=good
        h=t+j+int(joined)
        d=r-h
        uv=int(t==0)
        p=K(t,j) if joined else boolean(h)
        for s,w in [(uv,good-both),(uv+1,both)]:
            if w:
                row=rows[d,s]
                w*=m**j
                for i,a in enumerate(p):
                    row[i]+=w*a
    out=[0]*r
    for (d,s),row in rows.items():
        q=bridge(d,s)
        for i,a in enumerate(row):
            if a:
                for k,b in enumerate(q):
                    out[i+k]+=a*b
    assert min(out)>0 and out==out[::-1]
    return out

def gamma(H):
    n=len(H)-1
    a=list(H)
    g=[]
    for i in range(n//2+1):
        v=a[i]
        g.append(v)
        for k in range(n-2*i+1):
            a[i+k]-=v*C(n-2*i,k)
    assert not any(a)
    return g

def count_brackets(g):
    for div in (8,32,128):
        ct=0
        last=1
        for e in range(-150,26):
            for i in range(div,2*div):
                a=-i*(1<<max(e,0))
                b=div*(1<<max(-e,0))
                v=g[-1]
                powb=1
                for c in g[-2::-1]:
                    powb*=b
                    v=v*a+c*powb
                s=(v>0)-(v<0)
                if s and s!=last:
                    ct+=1
                    last=s
        ct+=last!=(-1)**(len(g)-1)
        if ct==len(g)-1:
            break
    return ct,div

for n in (73,2,3,4):
    H=generic(n,1)
    g=gamma(H)
    stamp("generic N,m",n,1,"H degree",len(H)-1,"H(0)",H[0],
          "SHA256 ascending comma-separated",sha256(",".join(map(str,H)).encode()).hexdigest())
    ct,div=count_brackets(g)
    stamp("gamma degree, certified distinct negative roots, grid",len(g)-1,ct,div)
    if n<5 or ct!=len(g)-1:
        print("gamma ascending",g,flush=True)
```
