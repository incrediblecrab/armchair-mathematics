```python
from collections import Counter
from functools import cache
from itertools import permutations, accumulate
from math import comb, factorial

def cells(sh):
    return [(i,j,w-1-j,sum(v>j for v in sh[i+1:]))
            for i,w in enumerate(sh) for j in range(w)]

def triples(n,cap):
    return [(a,b,n-a-b) for a in range(min(n,cap),-1,-1)
            for b in range(min(a,n-a),-1,-1) if 0<=n-a-b<=b]

def factors(pos,neg):
    d=Counter(pos)
    d.subtract(neg)
    return tuple(sorted((i,e) for i,e in d.items() if e))

perms=[(s,(-1)**sum(s[i]>s[j] for i in range(3) for j in range(i+1,3)))
       for s in permutations(range(3))]

def raw(r,mu,k,L):
    h,n=2*r,6*r
    b=(factorial(h)*(2*h)**n).bit_length()+2
    B=1<<b
    mask=(1<<(L*b))-1
    def apply(x,v,fs):
        if not x or v>=L:
            return 0
        x=(x<<(b*v))&mask
        for j,e in fs:
            assert j>0
            if j>=L:
                continue
            z=b*j
            if e>0:
                for _ in range(e):
                    x=(x-(x<<z))&mask
            else:
                for _ in range(-e):
                    s=z
                    while s<b*L:
                        x=(x+(x<<s))&mask
                        s*=2
        return x
    @cache
    def straight(cols):
        if cols[0]>k:
            return None
        box=cells(tuple(sum(z>i for z in cols) for i in range(cols[0])))
        return (sum(i for i,j,a,l in box),
                factors([k+j-i for i,j,a,l in box],[a+l+1 for i,j,a,l in box]))
    @cache
    def ep(js):
        if js[0]<0 or js[-1]>k:
            return 0
        return apply(1,sum(j*(j-1)//2 for j in js),
                     factors([u for j in js for u in range(k-j+1,k+1)],
                             [u for j in js for u in range(1,j+1)]))
    @cache
    def psi(top,bot):
        pos,neg=[],[]
        for i,j,a,l in cells(bot):
            A=top[i]-1-j
            if A==a or sum(w>j for w in top[i+1:])!=l:
                continue
            pos.extend((a+k*(l+1),A+1+k*l))
            neg.extend((a+1+k*l,A+k*(l+1)))
        return factors(pos,neg)
    coeff={}
    for tau in triples(n,3*k):
        a,beta,c=tau
        if a<mu[0] or c>mu[2]:
            continue
        x=0
        for v in triples(n-a,h):
            sv=straight(tuple(h-z for z in reversed(v)))
            if sv is None:
                continue
            for u in triples(c,h):
                su=straight(u)
                if su is None or any(i>j for i,j in zip(u,v)):
                    continue
                skew=sum(sign*ep(tuple(sorted(v[i]-u[s[i]]-i+s[i] for i in range(3))))
                         for s,sign in perms)
                x+=apply(skew&mask,su[0]+sv[0],su[1]+sv[1])
        for top,y in coeff.items():
            if not y or top[0]<a or top[2]>c:
                continue
            m=a+beta
            for j in range(max(top[2],m-top[0]),min(a,beta,top[1],m-top[1])+1):
                mid=(m-j,j)
                x-=apply(y,0,psi(top,mid)+psi(mid,(a,)))
        coeff[tau]=x&mask
        if tau==mu:
            break
    x=apply(coeff.get(mu,0),0,factors([a+1+k*l for i,j,a,l in cells(mu)],[]))
    out=[]
    for _ in range(L):
        y=x&(B-1)
        if 2*y>=B:
            y-=B
        out.append(y)
        x=(x-y)>>b
    return out

def norm(f,n):
    for _ in range(n):
        f=list(accumulate(f))
    return f

def layers(r,mu,p):
    S=p*(p+1)//2
    K=1+sum(a for i,j,a,l in cells(mu))
    f=raw(r,mu,K,2*K)
    assert not any(f[:S])
    g0=f[S:K]
    x=f[K:]
    for j in range(1,p+1):
        for i,v in enumerate(g0):
            x[S-j+i]+=v
    assert not any(x[:S])
    return g0,x[S:]

def full(r,mu,p,k):
    n,S=6*r,p*(p+1)//2
    T=sum(a+k*(l+1) for i,j,a,l in cells(mu))
    z=norm(raw(r,mu,k,T+1),n)
    D=T-n
    assert not any(z[D+1:]) and z[:D+1]==z[D::-1] and not any(z[:S])
    w=z[S:]
    # Divide N by q^S times all the forced q-integers [k-j].
    for j in range(1,p+1):
        m=k-j
        w=[v-(w[i-1] if i else 0) for i,v in enumerate(w)]
        for i in range(m,len(w)):
            w[i]+=w[i-m]
    E=D-2*S-sum(k-j-1 for j in range(1,p+1))
    # W starts at degree 0 in the shifted variable; its reciprocal
    # exponent is D-2S-deg(product [k-j]).
    assert not any(w[E+1:]) and w[:E+1]==w[E::-1]
    def stats(x):
        supp=[i for i,t in enumerate(x) if t]
        a,b=supp[0],supp[-1]
        return (a,b,len(supp),x[a:a+4],min(x[i] for i in supp),
                sum(v<0 for v in x),sum(x[i]>x[i+1] for i in range((a+b)//2)))
    print("FULL",mu,k,"N / stripped:",stats(z),stats(w),flush=True)

def all_first_order(r):
    n,p=6*r,r-1
    S=p*(p+1)//2
    mu=(3*r-1,2*r+1,r)
    g0,g1=layers(r,mu,p)
    assert min(g0)>=0
    m=n-p
    def con(g,h):
        return sum(v*comb(h-i+m-1,m-1) for i,v in enumerate(g) if v and i<=h)
    # At h=k+j, 0<=j<k, the stripped first-window coefficient is
    # con(g0,k+j)+con(g1,j), minimized at k=max(r,j+1).
    def lower(j):
        return con(g0,j+max(r,j+1))+con(g1,j)
    a0=max(i for i,v in enumerate(g0) if v)
    a1=max(i for i,v in enumerate(g1) if v)
    J=max(r,a1,a0//2)
    small=[lower(j) for j in range(J)]
    vals=[lower(j) for j in range(J,J+m+1)]
    ds=[]
    while vals:
        ds.append(vals[0])
        vals=[y-x for x,y in zip(vals,vals[1:])]
    assert ds[-1]==0  # polynomial of degree at most m-1 on j>=J
    print("ALL-k TWO-LAYER",mu,"J",J,"finite min",min(small),
          "first positive lower bound",next(((j,v) for j,v in enumerate(small) if v>0),None),
          "Newton signs",[(v>0)-(v<0) for v in ds[:-1]],
          "Newton endpoints",(ds[0],ds[-2]),flush=True)
    assert min(small)>=0 and min(ds)>=0
    # First k whose certified window actually sees a nonzero G1 term.
    a=next(i for i,v in enumerate(g1) if v)
    k=a+1
    d=S+k+a
    low=norm(raw(r,mu,k,d+1),n)
    v=[(g0[i] if i<len(g0) else 0)+(g1[i-k] if k<=i<k+len(g1) else 0)
       for i in range(2*k)]
    for j in range(1,p+1):
        v=[sum(v[max(0,i-(k-j)+1):i+1]) for i in range(len(v))]
    assert [0]*S+norm(v,m)==low
    print("FIRST VISIBLE G1",mu,"k,d",k,d,
          "normalized coefficient without/with G1",low[d]-g1[a],low[d],flush=True)

for r in (3,4,5):
    one=(3*r+1,2*r,r-1)
    two=(3*r-1,2*r+1,r)
    for k in (r+1,r+2):
        full(r,one,r,k)
    for k in (r,r+1,r+2):
        full(r,two,r-1,k)
    all_first_order(r)
```
