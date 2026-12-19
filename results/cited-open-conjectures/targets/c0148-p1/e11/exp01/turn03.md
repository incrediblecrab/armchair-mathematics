```python
from functools import lru_cache
from itertools import accumulate
from collections import Counter
from math import prod, factorial, comb
from time import monotonic

start = monotonic()
deadline = start + 268

@lru_cache(None)
def parts(n,hi):
    if not n:
        return ((),)
    return tuple((a,)+w for a in range(min(n,hi),0,-1) for w in parts(n-a,a))

def N(v):
    return sum(i*a for i,a in enumerate(v))

def conjugateN(v):
    return sum(comb(a,2) for a in v)

def hooks(v,d):
    return [d*(1+sum(b>=j for b in v[i+1:]))-(a-j)
            for i,a in enumerate(v) for j in range(1,a+1)]

def digits(s,B):
    out=[]
    while s:
        x = s & ((1<<B)-1)
        if x >= 1<<(B-1):
            x -= 1<<B
        out.append(x)
        s=(s-x)>>B
    return out

def terms(w,x,d,B):
    # Alternant expansion of t^(1-L)D_L s_x in the Schur basis, L=len(w).
    L=len(w)
    rad=L+1
    left=[0]
    for j in range(L-1):
        a,b=x[j+1],x[j]
        h=w[j]+1
        keep=a<=h<=b
        drop=a<h<=b+1
        if not (keep or drop):
            break
        left.append(left[-1]+(1 if keep and drop else rad if drop else 0))
    right=0
    out=[]
    for i in range(L-1,-1,-1):
        if i<len(left):
            forced,free=divmod(left[i]+right,rad)
            e=w[i]-i+(d+1)*forced
            assert e>=0
            # Encode the sign without requiring an extra sign field.
            k=B*e
            out.append((free,~k if (i+forced)&1 else k))
        if i:
            a,b=x[i],x[i-1]
            h=w[i]
            keep=a<=h<=b
            drop=a<h<=b+1
            if not (keep or drop):
                break
            right+=1 if keep and drop else rad if drop else 0
    return tuple(out)

def run(n,d):
    allp=parts(n,n)
    reps=[v for v in allp if v[0]>=5 and len(v)>=4 and
          max(a-b for a,b in zip(v,v[1:]+(0,)))<=d]
    if not reps:
        return None
    # Compare every dominance prefix simultaneously in independent unsigned lanes.
    t=(n+1).bit_length()+1
    ones=sum(1<<(i*t) for i in range(n))
    guard=ones<<(t-1)
    def packed(v):
        return sum(a<<(i*t) for i,a in enumerate(accumulate(v+(0,)*(n-len(v)))))
    rep_codes=[packed(v) for v in reps]
    records=[]
    for w in parts(n,max(v[0] for v in reps)):
        p=packed(w)
        if any((guard+h-p)&guard==guard for h in rep_codes):
            records.append((w,p))
    W=[w for w,_ in records]
    P=[p for _,p in records]
    wp=[w+(0,)*(n-len(w)) for w in W]
    ix={w:i for i,w in enumerate(W)}
    # (13) plus alternant extraction: a bound for the coefficient l1 norm,
    # uniform over every target length up to n, including the column target.
    M=factorial(n)**2*max(d**len(v)*max(d*len(v),v[0])**(n-len(v)) for v in reps)
    B=M.bit_length()+2
    Q=1<<B
    E=[sum(1<<(B*(a+d*j)) for j,a in enumerate(x)) for x in wp]
    strictsub=[(1<<(t*(len(w)-1)))//((1<<t)-1) for w in W]
    # The geometric quotient equals a word of len(w)-1 low lane bits.
    assert all(s==sum(1<<(t*j) for j in range(len(w)-1)) for w,s in zip(W,strictsub))
    # A matrix row depends on n,d,lambda but not on the Macdonald source.
    incoming=[None]*len(W)
    def row(j):
        if incoming[j] is None:
            lst=[]
            w=W[j]
            for i in range(j):
                if (guard+P[i]-P[j])&guard != guard:
                    continue
                a=terms(w,wp[i],d,B)
                if a:
                    lst.append((i,a))
            incoming[j]=lst
        return incoming[j]
    hi_deg=max(d*(n+N(v))+conjugateN(v)-n for v in reps)
    signmask=((1<<(B*(hi_deg+1)))-1)//(Q-1) << (B-1)
    tot,dist,lens=Counter(),Counter(),Counter()
    deepest=None
    for v in reps:
        if monotonic()>deadline:
            print("partial n,d",n,d,dict(tot),"of",len(reps),"sources",flush=True)
            return None
        H=d*(n+N(v))
        h=hooks(v,d)
        assert min(h)>0
        diag=(prod((Q**a-1)//(Q-1) for a in h) << (B*(H-sum(h))))
        root=ix[v]
        code=guard+P[root]
        eig=E[root]
        vals=[None]*len(W)
        for j in range(root,len(W)):
            w=W[j]
            if (code-P[j])&guard != guard:
                continue
            if j==root:
                s=diag
            else:
                den=eig-E[j]
                assert den
                rhs=0
                for i,mp in row(j):
                    f=vals[i]
                    if f is None:
                        continue
                    for a,k in mp:
                        if k<0:
                            rhs-=f[a]<<~k
                        else:
                            rhs+=f[a]<<k
                low=(den&-den).bit_length()-1
                assert (rhs>>low)<<low==rhs
                s,rem=divmod(rhs>>low,den>>low)
                assert rem==0,(v,w,d)
            f=[s]
            for _ in range(len(set(w))):
                f.append(f[-1]-(f[-1]<<(B*(d+1))))
            vals[j]=f
            if n==23 and d==1 and v==(5,4,4,3,3,2,1,1) and w==(4,4,4,3,3,2,1,1,1):
                assert s==Q**(H-54)*(Q+1)**17*(Q*Q+Q+1)**6*((Q**4-1)//(Q-1))**2
                print("Independent strict length-nine benchmark passed.",flush=True)
            if len(w)<=len(v) or (code-P[j]-strictsub[j])&guard != guard:
                continue
            assert abs(s).bit_length()<=B*(hi_deg+1)
            if s<0 or s&signmask:
                c=digits(s,B)
                neg=next(i for i,a in enumerate(c) if a<0)
                print("CANDIDATE for generic verification:",v,w,d,neg-H,c[neg],flush=True)
                raise SystemExit
            tot["strict"]+=1
            tot["zeros"]+=not s
            dist[N(w)-N(v)]+=1
            lens[len(w)]+=1
            if s and (deepest is None or N(w)-N(v)>deepest[0]):
                c=digits(s,B)
                lo=next(i for i,a in enumerate(c) if a)
                deepest=(N(w)-N(v),v,w,lo-H,len(c)-1-H,c[lo],c[-1],sum(c))
        tot["sources"]+=1
    print("ALL strict targets, no length cutoff:",n,d,dict(tot),
          "target lengths",(min(lens),max(lens)),"distances",(min(dist),max(dist)),
          "elapsed",round(monotonic()-start,1),flush=True)
    return tot,dist,lens,deepest

total,ds,ls=Counter(),Counter(),Counter()
best=None
for n in range(23,31):
    result=run(n,1)
    if result is None:
        break
    a,b,c,z=result
    total.update(a);ds.update(b);ls.update(c)
    if best is None or z[0]>best[0]:
        best=z
print("d=1 completed sizes only:",dict(total),"target length counts",sorted(ls.items()))
print("deepest (distance,nu,lambda,minpow,maxpow,first,last,q=1):",best)
print("elapsed seconds",round(monotonic()-start,1))
```
