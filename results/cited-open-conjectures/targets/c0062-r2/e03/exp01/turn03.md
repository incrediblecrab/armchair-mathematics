```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations
from math import factorial, prod
from time import monotonic

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((r,)+v for r in range(min(n, cap), 0, -1) for v in parts(n-r, r))

@cache
def kostka(lam, mu):
    if not mu:
        return int(not lam)
    return sum(kostka(v,mu[:-1]) for v in parts(sum(lam)-mu[-1],lam[0])
               if len(v)<=len(lam) and all(x >= (v[i] if i<len(v) else 0) >= y
                   for i,(x,y) in enumerate(zip(lam,lam[1:]+(0,)))))

@cache
def subsets(mask,r):
    return tuple(map(sum,combinations([1<<j for j in range(mask.bit_length())
                                       if mask>>j&1],r)))

def stat(lam):
    return sum(i*v for i,v in enumerate(lam))

def trans(lam):
    return tuple(sum(v>j for v in lam) for j in range(lam[0]))

def digits(x,w):
    mask=(1<<w)-1
    high=1<<(w-1)
    i=0
    while x:
        c=x&mask
        if c>=high:
            c-=mask+1
        if c:
            yield i,c
        x=(x-c)>>w
        i+=1

def pack(row,w,S):
    return sum(c<<(w*(a*S+b)) for a,b,c in row)

def hhl(lam,P,O):
    n=sum(lam)
    S=stat(lam)+1
    w=(2*factorial(n)**2).bit_length()+1
    cells=[(r,c) for r in reversed(range(len(lam))) for c in range(lam[r])]
    full=(1<<n)-1
    attacks=[]; below=[]; bonus=[]; off=0
    for i,(r,c) in enumerate(cells):
        attacks.append(sum(1<<j for j,(s,d) in enumerate(cells)
                           if j>i and (s==r or (s==r-1 and d<c))))
        below.append(1<<cells.index((r-1,c)) if r else 0)
        arm=lam[r]-1-c
        bonus.append(arm*S+1+sum(v>c for v in lam[r+1:]) if r else 0)
        if r:
            off+=arm
    single=[[w*((used&attacks[j]).bit_count()*S+
                (0 if used&below[j] else bonus[j])) for j in range(n)]
            for used in range(full+1)]
    @cache
    def shift(used,block):
        if not block:
            return 0
        bit=block&-block
        return single[used][bit.bit_length()-1]+shift(used,block-bit)
    @cache
    def fill(mask,mu):
        if not mask:
            return 1
        used=full^mask
        return sum(fill(mask^block,mu[1:])<<shift(used,block)
                   for block in subsets(mask,mu[0]))
    sch=[]
    off*=w*S
    for i,mu in enumerate(P):
        x=fill(full,mu)
        assert not x% (1<<off)
        sch.append((x>>off)-sum(O[j][i]*sch[j] for j in range(i)))
    fill.cache_clear(); shift.cache_clear()
    col=[[(p//S,p%S,c) for p,c in digits(x,w)] for x in sch]
    assert all(c>0 for row in col for a,b,c in row)
    return col

def numerators(n):
    P=parts(n,n); m=len(P)
    O=[[kostka(l,mu) for mu in P] for l in P]
    H={}
    for l in P:
        lt=trans(l)
        if lt not in H:
            H[l]=hhl(l,P,O)
        else:
            H[l]=[[(stat(lt)-b,stat(l)-a,c) for a,b,c in row] for row in H[lt]]
    K=[[[z for z in H[l][i] if z[0]==0] for l in P] for i in range(m)]
    assert all(K[i][i]==[(0,0,1)] for i in range(m))
    assert all(sum(c for a,b,c in K[i][j])==O[i][j]
               for i in range(m) for j in range(m))
    factors=[[r for count in Counter(mu).values() for r in range(1,count+1)] for mu in P]
    norm=[0]*m; td=[0]*m
    for i in reversed(range(m)):
        norm[i]=max(sum(c for a,b,c in H[l][i]) for l in P)
        td[i]=max(b for l in P for a,b,c in H[l][i])
        for j in range(i+1,m):
            if K[i][j]:
                norm[i]+=O[i][j]*norm[j]
                td[i]=max(td[i],max(b for a,b,c in K[i][j])+td[j])
    S=1+max(d+sum(f) for d,f in zip(td,factors))
    w=(2*max(norm)*(1<<n)).bit_length()+1
    T=1<<w
    K=[[pack(row,w,S) for row in line] for line in K]
    bs=[prod(1-T**r for r in f) for f in factors]
    for j,l in enumerate(P):
        x=[0]*m
        hooks=[(v-c-1,1+sum(y>c for y in l[r+1:])) for r,v in enumerate(l) for c in range(v)]
        diag=prod(1-(1<<(w*(a*S+b))) for a,b in hooks)
        at1=prod(1-T**(a+b) for a,b in hooks)
        for i in reversed(range(m)):
            x[i]=pack(H[l][i],w,S)-sum(K[i][h]*x[h] for h in range(i+1,m))
            A=bs[i]*x[i]
            assert bool(A)==bool(O[j][i])
            if i==j:
                assert A==diag
            if A:
                terms=[(p//S,p%S,c) for p,c in digits(A,w)]
                assert sum(c*T**(a+b) for a,b,c in terms)==K[j][i]*at1
                yield l,P[i],terms

def quotient(terms,k,n):
    p=[0]*(1+max(k*a+b for a,b,c in terms))
    for a,b,c in terms:
        p[k*a+b]+=c
    for _ in range(n):
        p=list(accumulate(p))
        assert p.pop()==0
    return p

def diff(x):
    return [b-a for a,b in zip(x,x[1:])]

def newton(x):
    while x:
        yield x[0]
        x=diff(x)

def check(n,l,mu,terms,C):
    B=max(b for a,b,c in terms)
    M=max(a for a,b,c in terms)
    Q={}
    for k in range(1,B+n+3):
        p=quotient(terms,k,n)
        if k>=B+1:
            Q[k]=p
        if min(p)<0:
            d=next(i for i,v in enumerate(p) if v<0)
            print("ACTUAL NEGATIVE",l,mu,k,d,p[d],flush=True)
            raise ArithmeticError
        if k<=B+2:
            C["finite"]+=1
        if k in (2,3):
            lo=next(i for i,v in enumerate(p) if v)
            hi=max(i for i,v in enumerate(p) if v)
            assert hi==k*stat(trans(l))+stat(mu) and p[hi]==1
            C["positive23"]+=sum(v>0 for v in p[:hi+1])
            C["zero23"]+=p[:hi+1].count(0)
            C["interiorzero23"]+=p[lo:hi+1].count(0)
            if (l,mu)==((5,4,2,1),(3,3,2,2,1,1)):
                print("Gram log cross-check",k,(lo,hi),p[40],flush=True)
                assert (lo,hi,p[40])==({2:(6,56,651920),3:(9,73,3454987)}[k])
        if n==9 and l in ((5,3,1),(4,3,2)) and mu==(3,2,2,1,1) and k in (2,3,11,B+3):
            i=(min(a for a,b,c in terms)+M)//2
            print("boundary",l,mu,"B,M,terms",B,M,len(terms),"k,i",k,i,
                  "d=ki-1,ki,ki+1",p[k*i-1:k*i+2],flush=True)
    def val(k,d):
        p=Q[k]
        return p[d] if d<len(p) else 0
    for i in range(M+1):
        for s in range(B+1):
            C["bands"]+=1
            z=list(newton([val(k,k*i+s) for k in range(B+3,B+n+3)]))
            if min(z)<0:
                if not C["failedBands"]:
                    print("first failed band",l,mu,i,s,B,z,flush=True)
                C["failedBands"]+=1
        if i<M:
            C["gaps"]+=1
            tri=[[val(B+1+u+v,(B+1+u+v)*i+B+u) for v in range(n-u)] for u in range(n)]
            bad=False
            while tri:
                if min(newton(tri[0]))<0:
                    bad=True
                tri=[[y-x for x,y in zip(row,nxt)] for row,nxt in zip(tri,tri[1:])]
            if bad:
                if not C["failedGaps"]:
                    print("first failed gap",l,mu,i,B,flush=True)
                C["failedGaps"]+=1

total=Counter()
for n in range(1,13):
    start=monotonic()
    C=Counter()
    for l,mu,terms in numerators(n):
        check(n,l,mu,terms,C)
        C["pairs"]+=1
    total.update(C)
    print("n",n,dict(C),"seconds",round(monotonic()-start,2),flush=True)
print("totals",dict(total),flush=True)
assert (total["pairs"],total["positive23"],total["zero23"])==(5763,700020,161915)
```
