```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial
from time import monotonic

# Test the realizable direct-sum family selected by EVERY failing group,
# not just the first failing group at each rank.
start = monotonic()
R = 32
shape_width = ((R+3)*factorial(R+2)*comb(R-1,3)).bit_length()+1
smask = (1 << shape_width)-1

def ev(g,a,k):
    y,sh = g[-1],k
    for v in reversed(g[:-1]):
        y = y*a+(v<<sh)
        sh += k
    return y

@cache
def separators(r):
    n,d = r-2,(r-1)//2
    A,f = [1],[1]+[0]*n
    for j in range(1,n+1):
        A = [((k+1)*A[k] if k<len(A) else 0)+((j-k)*A[k-1] if k else 0)
             for k in range(j)]
        c = comb(n,j)
        for k,v in enumerate(A):
            f[k+1] += c*v
    G = []
    for i in range(n//2+1):
        G.append(f[i]-sum(v*comb(n-2*j,i-j) for j,v in enumerate(G)))
    g = [(-1)**i*v for i,v in enumerate(G)]
    iv = []
    for e in range(-r-3,r+4):
        k,step = max(0,5-e),1<<max(0,e-5)
        a = 32*step
        v = ev(g,a,k)
        for _ in range(32):
            b = a+step
            w = ev(g,b,k)
            if not v:
                iv.append((a,a,k,0))
            elif w and (v>0)!=(w>0):
                iv.append((a,b,k,v>0))
            a,v = b,w
    assert len(iv)==len(g)-1
    out = []
    for j,(a,b,k,positive) in enumerate(iv[:d-1],1):
        for _ in range(110):
            if a==b:
                break
            c = a+b
            k += 1
            v = ev(g,c,k)
            if not v:
                a=b=c
            elif (v>0)==positive:
                a,b=c,2*b
            else:
                a,b=2*a,c
        def weight(lower):
            return tuple(((-1)**(j+i)*(a if ((i+j)%2==0)==lower else b)**i)
                         << (k*(d-i)) for i in range(d+1))
        out.append((weight(True),weight(False)))
    return out

def advance(st,b):
    D,A = st
    n = len(D)
    if not n:
        return [1]+[0]*(b-1),[0]*b
    tail,left = sum(D)+sum(A),0
    nd,na = [],[]
    for i in range(n+1):
        c = 1 if b==1 else comb(n+b-1-i,b-1)
        nd.append(c*tail)
        na.append(c*left << shape_width)
        if i<n:
            left += D[i]
            tail -= D[i]+A[i]
    return nd+[0]*(b-1),na+[0]*(b-1)

def merge(a,b):
    return tuple(list(map(int.__add__,x,y)) for x,y in zip(a,b))

families = defaultdict(set)
bad = Counter()
def collect(ds):
    k = len(ds)
    for i in range(1,R-k+1):
        base,one,two,three = ([],[]),None,{},{}
        for s in range(1,R):
            if k==3:
                for j,st in two.items():
                    new = advance(st,ds[2]+1)
                    for l in range(j+1,s):
                        three[j,l] = merge(advance(three[j,l],1),new)
                    three[j,s] = new
            if one is not None:
                new = advance(one,ds[1]+1)
                for j in range(i+1,s):
                    two[j] = merge(advance(two[j],1),new)
                two[s] = new
            if s>=i:
                new = advance(base,ds[0]+1)
                one = new if one is None else merge(advance(one,1),new)
            base = advance(base,1)
            if s<max(4,i+k-1):
                continue
            r,d = s+1,s//2
            for key,st in (three if k==3 else two).items():
                v = sum(st[0])+sum(st[1])
                c = [(v>>(shape_width*u)) & smask for u in range(d+1)]
                failed = 0
                for lo,hi in separators(r):
                    if sum(map(int.__mul__,lo,c))<=0:
                        assert sum(map(int.__mul__,hi,c))<0
                        failed += 1
                if failed:
                    h = (i,)+((key,) if k==2 else key)
                    A = tuple(sorted((u,u+b-a) for u,a,b in zip(ds,(0,)+h,h)))
                    families[r].add((A,s-h[-1]))
                    bad[ds,"groups"] += 1
                    bad[ds,"signs"] += failed

collect((2,1))
collect((1,1,1))
assert tuple(bad[p,"groups"] for p in ((2,1),(1,1,1)))==(255,2929)
print("matched failing groups/signs",dict(bad),"distinct (rank,Q) families",
      sum(map(len,families.values())),flush=True)

# For blocks (d,n) of Q, the corresponding full block of Q* is U_{n-d,n}.
# In a proper flat of this uniform matroid, each restricted element is free.
# This enumerates actual lower intervals, independently of the shape test.
Y = 1 << 64
WID = (factorial(2*R+4) << (5*R+32)).bit_length()
B = 1 << WID
def pack(v):
    return sum(c << (WID*i) for i,c in enumerate(v))
def unpack(v,n):
    out=[]
    for _ in range(n):
        c = v % B
        if c>B//2:
            c -= B
        out.append(c)
        v = (v-c)//B
    assert not v
    return tuple(out)

K = [pack([(-1)**(g+1)]*(g+1)) for g in range(R+1)]
VK = [pack([(-1)**(g+1)]*g) for g in range(R+1)]
W = [pack([(-1)**(g-i)*comb(g+1-i,i) for i in range((g+1)//2+1)])
     for g in range(R)]
last = [1]+[-W[g-1] for g in range(1,R)]

@cache
def rk(A):
    return sum(n-d for d,n in A)

@cache
def splits(A):
    ans = Counter()
    for mask in range(1<<len(A)):
        sub = tuple(a for i,a in enumerate(A) if mask>>i & 1)
        p = 1
        for i,(d,n) in enumerate(A):
            if not (mask>>i & 1):
                p *= sum(comb(n,j) << (64*j) for j in range(n-d))
        ans[sub] += p
    return tuple(ans.items())

@cache
def free(j):
    return (1+Y)**j

def entries(p):
    while p:
        yield p & (Y-1)
        p >>= 64

@cache
def data(A,b):
    k = rk(A)+b
    if not k:
        return 1,1
    fs,gs = [0]*(k+1),[0]*(k+1)
    for sub,p in splits(A):
        for i,mult in enumerate(entries(p*free(b))):
            gap = k-rk(sub)-i
            if not gap or not mult:
                continue
            F,G = data(sub,i)
            fs[gap] += mult*F
            gs[gap] += mult*G
    return (sum(fs[g]*K[g] for g in range(1,k+1)),
            sum(gs[g]*W[g-1] for g in range(1,k+1)))

@cache
def basis(r):
    return tuple(pack([0]*i+[comb(r-1-2*i,j) for j in range(r-2*i)])
                 for i in range((r-1)//2+1))

def check(r,A,L):
    # Newton columns about m=1: choose j of m-1 distinguished free elements.
    # The L Q-loops and the first external element supply L+1 more free slots.
    H,G = [0]*r,[0]*r
    for sub,p in splits(A):
        mult = tuple(entries(p*free(L+1)))
        for i in range(r-rk(sub)):
            gap = r-rk(sub)-i
            F,V = data(sub,i)
            hp,gp = F*VK[gap],V*last[gap-1]
            for u in range(min(i+1,len(mult))):
                H[i-u] += hp*mult[u]
                G[i-u] += gp*mult[u]
    d = (r-1)//2
    uncert = []
    for j,g in enumerate(G):
        c = unpack(g,d+1)
        assert sum(map(int.__mul__,c,basis(r)))==H[j]
        if min(c[0],c[-1])<int(j==0):
            uncert.append((j,"endpoint"))
        for l,(lo,hi) in enumerate(separators(r),1):
            bound = (sum(map(int.__mul__,c,lo)) if min(c)>=0 else
                     sum(v*(a if v>=0 else b) for v,a,b in zip(c,lo,hi)))
            if bound<int(j==0):
                uncert.append((j,l))
    return uncert

total,cols,miss = 0,0,[]
for r in sorted(families):
    for A,L in sorted(families[r]):
        assert sum(n for d,n in A)+L==r+2 and sum(d for d,n in A)==3
        u = check(r,A,L)
        if u:
            miss.append((r,A,L,u))
        total += 1
        cols += r
    print("rank",r,"distinct families",len(families[r]),"cumulative",total,
          "uncertified",len(miss),"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>242:
        break
print("checked",total,"Newton columns agreeing by flags and K^-1 V",cols,
      "uncertified families",len(miss),"first three",miss[:3],flush=True)
```
