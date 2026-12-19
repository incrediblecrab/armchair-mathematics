```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial, prod, lcm
from collections import deque
import sympy as sp

# A maximum-weight upper set tests all the coupled shift allocations at
# once. No enumeration of upper sets and no floating-point LP tolerance.
def allocations(r,L):
    if r==1:
        yield (L,)
    else:
        for i in range(L+1):
            for v in allocations(r-1,L-i):
                yield (i,)+v

def poset(r,L):
    ds=sorted(allocations(r,L), key=lambda d:sum(i*k for i,k in enumerate(d)),
              reverse=True)
    index={d:i for i,d in enumerate(ds)}
    edges=[]
    reach=[]
    for a,d in enumerate(ds):
        targets=set()
        for i,j in combinations(range(r),2):
            if d[i]<=d[j]: continue
            v=list(d)
            v[i],v[j]=v[j],v[i]
            targets.add(index[tuple(v)])
            v=list(d)
            v[i]-=1
            v[j]+=1
            targets.add(index[tuple(v)])
        mask=1<<a
        for b in targets: mask|=reach[b]
        reach.append(mask)
        edges.append(tuple(targets))
    return ds,edges,reach

def witness(weights,edges,reach):
    # Fast sufficient transport: positive mass can be charged to any
    # negative mass above it. If greedy fails, solve the exact min-cut.
    pos=[i for i,v in enumerate(weights) if v>0]
    if not pos: return ()
    rem=[max(0,-v) for v in weights]
    negmask=sum(1<<i for i,v in enumerate(rem) if v)
    for i in pos:
        need=weights[i]
        m=reach[i]&negmask
        while need and m:
            j=m.bit_length()-1
            take=min(need,rem[j])
            rem[j]-=take
            need-=take
            m^=1<<j
            if rem[j]==0: negmask^=1<<j
        if need: break
    else: return ()

    n=len(weights)
    s,t=n,n+1
    G=[[] for _ in range(n+2)]
    def arc(a,b,c):
        f=[b,c,None]
        rev=[a,0,f]
        f[2]=rev
        G[a].append(f)
        G[b].append(rev)
    cap=sum(weights[i] for i in pos)
    for i,v in enumerate(weights):
        if v>0: arc(s,i,v)
        if v<0: arc(i,t,-v)
        for j in edges[i]: arc(i,j,cap+1)
    flow=0
    while flow<cap:
        lev=[-1]*(n+2)
        lev[s]=0
        q=deque([s])
        while q:
            a=q.popleft()
            for b,c,_ in G[a]:
                if c and lev[b]<0:
                    lev[b]=lev[a]+1
                    q.append(b)
        if lev[t]<0:
            A=tuple(i for i in range(n) if lev[i]>=0)
            assert sum(weights[i] for i in A)==cap-flow>0
            return A
        ptr=[0]*(n+2)
        def augment(a,lim):
            if a==t: return lim
            while ptr[a]<len(G[a]):
                edge=G[a][ptr[a]]
                b,c,back=edge
                if c and lev[b]==lev[a]+1:
                    got=augment(b,min(lim,c))
                    if got:
                        edge[1]-=got
                        back[1]+=got
                        return got
                ptr[a]+=1
            return 0
        while flow<cap:
            got=augment(s,cap-flow)
            if not got: break
            flow+=got
    return ()

def gap_jet(d,K):
    # Delta(N+(1+e)d) as a polynomial in e and the nonnegative gaps.
    # Each gap exponent is <= floor(r^2/4) <32 in the tested ranks.
    r=len(d)
    f=[{0:1}]+[{} for _ in range(K)]
    for i,j in combinations(range(r),2):
        a=d[j]-d[i]
        b=j-i+a
        inc=tuple(1<<(5*h) for h in range(i,j))
        nxt=[{} for _ in f]
        for k,poly in enumerate(f):
            v=nxt[k]
            w=nxt[k+1] if k<K else None
            for m,c in poly.items():
                if b: v[m]=v.get(m,0)+b*c
                for h in inc: v[m+h]=v.get(m+h,0)+c
                if a and w is not None: w[m]=w.get(m,0)+a*c
        f=nxt
    return f

def getcaps(r,L):
    ds,edges,reach=poset(r,L)
    n=len(ds)
    K=4-L
    mats=[gap_jet(d,K) for d in ds]
    mon=sorted(set().union(*(p.keys() for mat in mats for p in mat)))
    fac=[factorial(L)//prod(map(factorial,d)) for d in ds]
    # Only request signs that occur in the quartic lower bound.
    # S,N = signed coefficient, its negative; P,M = its positive,
    # negative parts before summation over allocations.
    if L==3: wanted=((1,"S"),(0,"P"))
    elif L==2: wanted=((1,"S"),(0,"P"),(2,"N"),(1,"M"),(0,"M"))
    else: wanted=((1,"S"),(0,"P"),(2,"N"),(1,"M"),(0,"M"),
                  (3,"S"),(2,"P"),(1,"P"))
    caps={w:F(0) for w in wanted}
    for m in mon:
        jets=[[fac[i]*mats[i][k].get(m,0) for i in range(n)] for k in range(K+1)]
        den=jets[0]
        if min(den)<0:
            assert not witness([-v for v in den],edges,reach),(r,L,m,"negative denominator")
        for k,typ in wanted:
            row=jets[k]
            if typ=="S": num=row
            elif typ=="N": num=[-v for v in row]
            elif typ=="P": num=[max(0,v) for v in row]
            else: num=[max(0,-v) for v in row]
            # Each witness strictly increases the rational cap. A completed
            # pass proves it coefficient by coefficient for every upper set.
            while True:
                cap=caps[k,typ]
                a,b=cap.numerator,cap.denominator
                weights=[b*x-a*y for x,y in zip(num,den)]
                A=witness(weights,edges,reach)
                if not A: break
                bot=sum(den[i] for i in A)
                top=sum(num[i] for i in A)
                if bot<=0:
                    print("uncertifiable cap",r,L,k,typ,"gap monomial",m,
                          "allocations",[ds[i] for i in A],"numerator/denominator",top,bot,
                          flush=True)
                    return None
                caps[k,typ]=F(top,bot)
    print("r,L",r,L,"allocations, gap monomials",n,len(mon),"certified caps",
          {str(k)+s:str(v) for (k,s),v in caps.items()},flush=True)
    return caps

@cache
def H(n):
    return sum((F(1,i) for i in range(1,n+1)),F(0))

def margins(r,c,U,Q):
    def cost(L,k,negative=False):
        S,P=("N","M") if negative else ("S","P")
        return c[L][k,S]+sum(c[L][k-h,P]*(L*U)**h/factorial(h)
                              for h in range(1,k+1))
    B=comb(r,2)
    s3=Q(3)+B-cost(3,1)
    s2=s3*Q(2)+comb(B,2)-2-B*cost(2,1)-cost(2,2,True)
    s1=(s2*Q(1)+comb(B,3)-B-F(1,2)-(comb(B,2)-1)*cost(1,1)
        -B*cost(1,2,True)-cost(1,3))
    return s3,s2,s1

def certify(r,c):
    z=sp.Symbol("z")
    U=3+z
    M0=64
    while True:
        polys=[sp.Poly(v,z) for v in margins(r,c,U,lambda L:M0*U/(2*(L+1)))]
        if all(min(p.all_coeffs())>=0 for p in polys): break
        M0+=1
        if M0>1024: raise ArithmeticError("no certified tail through 1024")
    fail=[]
    for m in range(r,M0):
        def Q(L):
            return max(0,F(m+L,L+1)*(H(m+L)-H(2*L+1)))
        if min(margins(r,c,H(m)-1,Q))<0: fail.append(m)
    print("rank",r,"uniform tail M >=",M0,"shifted margins",[p.as_expr() for p in polys],
          "exact remaining maxima",fail,flush=True)
    return fail

def finite(r,fail):
    if not fail:
        print("rank",r,"no finite exceptions",flush=True)
        return
    from math import gcd
    M=max(fail)
    @cache
    def f(n):
        v=[1,0,0,0,0]
        for h in range(1,n+1):
            a=n+1-h
            v=[a*v[k]+(h*v[k-1] if k else 0) for k in range(5)]
        return v
    scale={n:gcd(*(x for i in range(r) for x in f(n-1+i))) for n in range(1,M+1)}
    A={(n,i):tuple(x//scale[n] for x in f(n-1+i)) for n in scale for i in range(r)}
    @cache
    def sub(N):
        if not N: return (1,0,0,0,0)
        i=len(N)-1
        a=b=c=d=e=0
        for j,n in enumerate(N):
            v,w,x,y,z=A[n,i]
            h,k,l,m,p=sub(N[:j]+N[j+1:])
            s=1 if (i+j)%2==0 else -1
            a+=s*v*h
            b+=s*(v*k+w*h)
            c+=s*(v*l+w*k+x*h)
            d+=s*(v*m+w*l+x*k+y*h)
            e+=s*(v*p+w*m+x*l+y*k+z*h)
        return a,b,c,d,e
    total=sum(comb(m-1,r-1) for m in fail)
    if total>2500000:
        print("rank",r,"finite box requires",total,"minors; not claiming it exhausted",flush=True)
        return
    count=neg=zero=0
    least=None
    for m in fail:
        for pref in combinations(range(1,m),r-1):
            N=pref+(m,)
            coeff=0
            for j,n in enumerate(N):
                a,b,c,d,e=A[n,r-1]
                v,w,x,y,z=sub(N[:j]+N[j+1:])
                term=a*z+b*y+c*x+d*w+e*v
                coeff+=term if (r-1+j)%2==0 else -term
            count+=1
            if coeff<=0:
                print("full quartic",coeff*prod(scale[n] for n in N),
                      "I",tuple(range(r)),"J",tuple(n-1 for n in N),
                      "D",sum(N)-r+comb(r,2),flush=True)
            neg+=coeff<0
            zero+=coeff==0
            if least is None or coeff<=least[0]:
                item=(coeff*prod(scale[n] for n in N),N)
                if least is None or item<least: least=item
    print("rank",r,"direct finite count,negative,zero,minimum(c4,N)",
          count,neg,zero,least,flush=True)
    sub.cache_clear()

for r in (5,6):
    caps={L:getcaps(r,L) for L in (1,2,3)}
    if all(v is not None for v in caps.values()):
        finite(r,certify(r,caps))
```
