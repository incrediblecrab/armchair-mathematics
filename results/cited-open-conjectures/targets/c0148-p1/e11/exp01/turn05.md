```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import factorial, prod, comb
from time import monotonic

start = monotonic()

@lru_cache(None)
def parts(n,h):
    if not n:
        return ((),)
    return tuple((a,)+p for a in range(min(n,h),0,-1) for p in parts(n-a,a))

def representative(v,n):
    b=sorted(a+i for i,a in enumerate(v+(0,)*(n-len(v))))
    w=tuple(a-i for i,a in enumerate(b) if a!=i)
    assert sum(w)==n and all(0<=a-b<=1 for a,b in zip(w,w[1:]+(0,)))
    return w

def hookdata(v):
    return [(v[i]-j,1+sum(b>=j for b in v[i+1:]),j)
            for i in range(len(v)) for j in range(1,v[i]+1)]

def N(v):
    return sum(i*a for i,a in enumerate(v))

def encoded_entry(w,x):
    # Schur matrix of t^(1-L) D_L at t=q^-1, before Kronecker evaluation.
    L=len(w)
    radix=L+1
    left=[0]
    for j in range(L-1):
        a,b,h=x[j+1],x[j],w[j]+1
        keep=a<=h<=b
        drop=a<h<=b+1
        if not (keep or drop):
            break
        left.append(left[-1]+(1 if keep and drop else radix if drop else 0))
    right=0
    mp=Counter()
    for i in range(L-1,-1,-1):
        if i<len(left):
            forced,free=divmod(left[i]+right,radix)
            e=w[i]-i+2*forced
            assert e>=0
            mp[e,free]+=1 if (i+forced)%2==0 else -1
        if i:
            a,b,h=x[i],x[i-1],w[i]
            keep=a<=h<=b
            drop=a<h<=b+1
            if not (keep or drop):
                break
            right+=1 if keep and drop else radix if drop else 0
    return tuple((e,f,sg) for (e,f),sg in mp.items() if sg)

def digits(z,B):
    Q=1<<B
    out=[]
    while z:
        a=z&(Q-1)
        if a>=Q//2:
            a-=Q
        out.append(a)
        z=(z-a)>>B
    return out

previous={23:2343,24:3419,25:5209,26:7347,27:10995,28:15666,29:21984,30:30615}
total=Counter()
for n in range(1,31):
    pp=parts(n,n)
    orbits=Counter(representative(p,n) for p in pp)
    b=(n+1).bit_length()+1
    g=sum(1<<(i*b+b-1) for i in range(n))
    codes={p:sum(a<<(i*b) for i,a in enumerate(accumulate(p+(0,)*(n-len(p))))) for p in pp}
    need={p:sum(1<<(b*i) for i in range(len(p)-1)) for p in pp}
    established=0
    nonzeros=0
    roots=[]
    for v,mult in orbits.items():
        code=g+codes[v]
        nonzeros+=mult*sum((code-codes[w])&g==g for w in pp)
        if n>=23 and v[0]>=5:
            assert len(v)>=5
            established+=sum(len(w)>len(v) and (code-codes[w]-need[w])&g==g for w in pp)
        else:
            roots.append(v)
    assert established==previous.get(n,0)
    W=[p for p in pp if p[0]<=max(v[0] for v in roots)]
    X=[p+(0,)*(n-len(p)) for p in W]
    ix={p:i for i,p in enumerate(W)}
    raw=[hookdata(v) for v in roots]
    norm=max(prod(1 if j==1 else max(1,abs(l-a-1)) for a,l,j in cc) for cc in raw)
    B=(factorial(n)*2**n*norm).bit_length()+2
    Q=1<<B
    eig=[sum(1<<(B*(a+i)) for i,a in enumerate(x)) for x in X]
    rows={}
    def row(j):
        if j not in rows:
            w=W[j]
            lo=g-codes[w]
            ent=[]
            for i in range(j):
                if (lo+codes[W[i]])&g!=g:
                    continue
                a=encoded_entry(w,X[i])
                if a:
                    ent.append((i,tuple((B*e,f,sg) for e,f,sg in a)))
            rows[j]=ent
        return rows[j]
    strict=zeros=0
    for v,cc in zip(roots,raw):
        root=ix[v]
        H=n+N(v)
        D=H+sum(comb(a,2) for a in v)-n
        signmask=(((1<<(B*(D+1)))-1)//(Q-1))<<(B-1)
        hs=[l-a for a,l,j in cc]
        assert min(hs)>0
        diag=prod((Q**h-1)//(Q-1) for h in hs)<<(B*(H-sum(hs)))
        code=g+codes[v]
        val=[None]*len(W)
        for j in range(root,len(W)):
            w=W[j]
            gaps=code-codes[w]
            if gaps&g!=g:
                continue
            if j==root:
                s=diag
            else:
                rhs=0
                for i,mp in row(j):
                    f=val[i]
                    if f is None:
                        continue
                    for k,a,sg in mp:
                        if sg==1:
                            rhs+=f[a]<<k
                        elif sg==-1:
                            rhs-=f[a]<<k
                        else:
                            rhs+=(sg*f[a])<<k
                den=eig[root]-eig[j]
                assert den
                z=(den&-den).bit_length()-1
                assert (rhs>>z)<<z==rhs
                s,rem=divmod(rhs>>z,den>>z)
                assert rem==0
            f=[s]
            for _ in range(len(set(w))):
                f.append(f[-1]-(f[-1]<<(B*2)))
            val[j]=f
            if len(w)<=len(v) or (gaps-need[w])&g!=g:
                continue
            assert abs(s).bit_length()<=B*(D+1)
            if s<0 or s&signmask:
                c=digits(s,B)
                k=next(k for k,a in enumerate(c) if a<0)
                print("CANDIDATE for independent generic verification",v,w,1,k-H,c[k],flush=True)
                raise SystemExit
            strict+=1
            zeros+=not s
    print("degree",n,"new/previous irreducible pairs",(strict,established),
          "new zeros",zeros,"all-mu dominated after sorting",nonzeros,
          "all-mu outside support",len(pp)**2-nonzeros,flush=True)
    total.update(degrees=1,new_strict=strict,prior_strict=established,
                 strict_zeros=zeros,partitions=len(pp),orbits=len(orbits),
                 dominated=nonzeros,outside=len(pp)**2-nonzeros)
print("d=1 closure totals, n=1..30:",dict(total),"seconds",round(monotonic()-start,1))
```
