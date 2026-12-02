```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial, gcd
from time import monotonic
import sys
sys.set_int_max_str_digits(0)

@cache
def gb(n,k,q):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return 1
    return gb(n-1,k-1,q) + q**k * gb(n-1,k,q)

@cache
def spanning(j,k,s):
    N=(s**j-1)//(s-1)
    if not j <= k <= N: return 0
    return comb(N,k)-sum(gb(j,v,s)*spanning(v,k,s) for v in range(j))

@cache
def eligible(j,k,c,s):
    return sum(gb(j,v,s)*spanning(v,k,s)
               for v in range(max(0,k-c+1),min(k,j)+1))

@cache
def seg(n):
    return tuple((-1)**i*comb(n-i,i) for i in range(n//2+1))

def add(dst,src,w):
    for i,c in enumerate(src): dst[i]+=w*c

def merge(rows,n,chow=False):
    out=[0]*((n-int(chow))//2+1)
    for j in range(n):
        g=n-j
        for v,c in enumerate(seg(g-int(chow))):
            w=c if g%2 else -c
            for u,z in enumerate(rows[j]): out[u+v]+=w*z
    return tuple(out)

@cache
def prodF(i,k,q):
    n=i+k
    if not n: return (1,)
    rows=[[0]*(j//2+1) for j in range(n)]
    for h in range(i+1):
        for l in range(k+1):
            if h+l<n: add(rows[h+l],prodF(h,l,q),gb(i,h,q)*comb(k,l))
    return merge(rows,n)

@cache
def lower(a,q,b,s):
    n=a+b
    rows=[[0]*(j//2+1) for j in range(n)]
    for i in range(a):
        for k in range(n-i):
            w=gb(a,i,q)*eligible(b,k,a-i,s)
            if w: add(rows[i+k],prodF(i,k,q),w)
    for h in range(b): add(rows[a+h],specialF(a,q,h,s),gb(b,h,s))
    return tuple(map(tuple,rows))

@cache
def specialF(a,q,b,s):
    return merge(lower(a,q,b,s),a+b)

def gamma(a,q,b,s,R):
    return merge(lower(a,q,b,s),R,True)

def chow(G,R):
    d=R-1
    return tuple(sum(c*comb(d-2*i,j-i) for i,c in enumerate(G)
                     if 0<=j-i<=d-2*i) for j in range(d+1))

def primitive(A):
    while A and not A[-1]: A.pop()
    if not A: return []
    g=gcd(*A)
    return [v//g for v in A]

def sturm(P):
    A=primitive(list(P))
    B=primitive([i*A[i] for i in range(1,len(A))])
    chain=[A]
    while B:
        chain.append(B)
        C=A[:]
        while len(C)>=len(B):
            shift=len(C)-len(B)
            h=gcd(C[-1],B[-1])
            mul=abs(B[-1])//h
            sub=C[-1]//h*(1 if B[-1]>0 else -1)
            C=[v*mul for v in C]
            for i,v in enumerate(B): C[shift+i]-=sub*v
            C=primitive(C)
        A,B=B,[-v for v in C]
    def var(seq):
        sig=[v>0 for v in seq if v]
        return sum(x!=y for x,y in zip(sig,sig[1:]))
    return len(chain[0])-len(chain[-1]), (
        var([(-1)**(len(p)-1)*p[-1] for p in chain]),
        var([p[0] for p in chain]),var([p[-1] for p in chain]))

def labelled_ranks(d,p):
    pts=[v for v in product(range(p),repeat=d) if next((x for x in v if x),0)==1]
    @cache
    def insert(basis,v):
        v=list(v)
        for j,row in basis:
            h=v[j]
            if h: v=[(u-h*w)%p for u,w in zip(v,row)]
        if not any(v): return basis
        j=next(i for i,x in enumerate(v) if x)
        inv=pow(v[j],-1,p)
        return tuple(sorted(basis+((j,tuple(u*inv%p for u in v)),)))
    bases=[()]
    for pt in pts: bases += [insert(B,pt) for B in bases]
    return len(pts),list(map(len,bases))

def labelled(a,q,b,s,R):
    na,ra=labelled_ranks(a,q)
    nb,rb=labelled_ranks(b,s)
    top=(1<<(na+nb))-1
    rk=[min(R,u+y.bit_count(),a+v) for y,v in enumerate(rb) for u in ra]
    flats=[]
    for f,r in enumerate(rk):
        rest=top^f
        while rest:
            bit=rest&-rest
            if rk[f|bit]==r: break
            rest-=bit
        else: flats.append(f)
    flats.sort(key=rk.__getitem__)
    mu,H={},{}
    for t in flats:
        if t==0:
            mu[t]={0:1}
            H[t]=(1,)
            continue
        rt=rk[t]
        rev={}
        for w in flats:
            if rk[w]>=rt: break
            if w&~t: continue
            for u,m in mu[w].items():
                if u not in rev: rev[u]=[0]*(rt-rk[u]+1)
                rev[u][rk[w]-rk[u]]+=m
        mu[t]={t:1}
        ht=[0]*rt
        for u,poly in rev.items():
            mu[t][u]=poly[-1]=-sum(poly)
            gap=rt-rk[u]
            prefix=0
            for j in range(gap):
                prefix+=poly[j]
                k=(-1)**(gap+1)*prefix
                for i,c in enumerate(H[u]): ht[i+j]+=c*k
        H[t]=tuple(ht)
    return len(flats),H[top]

for key in [(2,2,3,2,5),(3,2,2,2,5),(2,7,3,2,5),(3,2,2,7,5),
            (3,2,3,2,5),(3,2,3,2,6)]:
    N,H=labelled(*key)
    assert H==chow(gamma(*key),key[-1])
    print("labelled defining inversion",key,"flats",N,"H ascending",H,
          "Chow square-free degree, variations",sturm(H),flush=True)

def split_cert(G):
    # Bernstein coefficients of (1-z)^m Gamma(-2^e*z/(1-z)), up to positive scale.
    m=len(G)-1
    assert min(G)>0
    e=(G[0].bit_length()-G[-1].bit_length())//m
    v=[(-1)**i*(c << (e*i-min(0,e*m)))*(factorial(m)//comb(m,i))
       for i,c in enumerate(G)]
    pending=[(v,0)]
    roots=maxdepth=0
    while pending:
        row,depth=pending.pop()
        maxdepth=max(maxdepth,depth)
        signs=[v>0 for v in row if v]
        changes=sum(u!=v for u,v in zip(signs,signs[1:]))
        if changes<=1:
            roots+=changes
            continue
        if depth>=260: return None,maxdepth
        left,right=[],[]
        for j in range(m+1):
            left.append(row[0]<<(m-j))
            right.append(row[-1]<<(m-j))
            row=[u+v for u,v in zip(row,row[1:])]
        if left[-1]==0: roots+=1
        pending.append((left,depth+1))
        pending.append((right[::-1],depth+1))
    return roots,maxdepth

fields=(2,16,2**16,2**64)
# Front-load the large, unequal dimensions, including both orders.
dims=sorted({(u,v) for u,v in product((3,7,10,14),repeat=2) if u+v<=24},
            key=lambda p:(-sum(p),p))
dims+=sorted(set(product(range(2,9),repeat=2))-set(dims))
counts=Counter()
fallbacks=Counter()
largest_depth=0
clock=monotonic()
completed=[]
for a,b in dims:
    for q,s in product(fields,repeat=2):
        for R in range(5,a+b+1):
            key=(a,q,b,s,R)
            G=gamma(*key)
            count,depth=split_cert(G)
            largest_depth=max(largest_depth,depth)
            if count!=len(G)-1:
                sd,V=sturm(G)
                fallbacks[R]+=1
                if V[0]-V[1]!=sd:
                    H=chow(G,R)
                    print("HIT",key,"gamma",G,"H ascending",H,"H Sturm",sturm(H),flush=True)
                    raise SystemExit
            counts[R]+=1
    completed.append((a,b))
    if monotonic()-clock>205: break
print("field orders",fields,"completed ordered dimension pairs",completed)
print("certified by rank",sorted(counts.items()),"total",sum(counts.values()),
      "maximum Bernstein depth",largest_depth,"Sturm fallbacks",dict(fallbacks),flush=True)
```
