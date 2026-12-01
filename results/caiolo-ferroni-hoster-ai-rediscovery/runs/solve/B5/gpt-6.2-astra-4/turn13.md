```python
from math import comb, gcd, prod
from functools import lru_cache
from itertools import product
import random, time

@lru_cache(None)
def gb(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    if q==1: return comb(n,k)
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def add(row,p,weight,length):
    # Add weight * p * (1+x+...+x^(length-1)).
    for i,v in enumerate(p):
        a=v*weight
        for j in range(i,i+length): row[j]+=a

@lru_cache(None)
def pgF(k,q):
    if k==0: return (1,)
    f=[0]*(k+1)
    for i in range(k):
        add(f,pgF(i,q),(-1)**(k-i-1)*gb(k,i,q),k-i+1)
    return tuple(f)

def pgrows(j,q):
    return [tuple(gb(j,k,q)*z for z in pgF(k,q)) for k in range(j+1)]

def fiber(A,d,Q,B,R):
    # Independent recalculation using UPWARD incidence counts.
    # A[k] is the sum of F* for rank-k flats of the center matroid.
    # B is a list of (rank, subfield size) for direct-sum projection components.
    # S[k] is the analogous sum for the new matroid, truncated to rank R.
    S=[[0]*(k+1) for k in range(R)]
    for k,row in enumerate(A[:R]): S[k]=list(row)
    states={}
    for ks in product(*(range(min(n,R-1)+1) for n,q in B)):
        k=sum(ks)
        if not 0<k<R: continue
        mult=prod(gb(n,u,q) for (n,q),u in zip(B,ks))
        for c in range(min(d,R-1-k)+1):
            h=k+c
            f=[0]*(h+1)
            for i,a in enumerate(A[:c+1]):
                weight=gb(d-i,c-i,Q)*Q**((d-c)*k)
                add(f,a,(-1)**(h-i-1)*weight,h-i+1)
            for (ls,b),row in states.items():
                if b>c or any(y>x for y,x in zip(ls,ks)): continue
                j=sum(ls)
                weight=prod(gb(x,y,q) for x,y,(_,q) in zip(ks,ls,B))
                weight*=gb(d-b,c-b,Q)*Q**((d-c)*(k-j))
                add(f,row,(-1)**(h-b-j-1)*weight,h-b-j+1)
            states[ks,c]=f
            for i,v in enumerate(f): S[h][i]+=mult*v
    F=[0]*(R+1); H=[0]*R
    for i,a in enumerate(S):
        add(F,a,(-1)**(R-i-1),R-i+1)
        add(H,a,(-1)**(R-i-1),R-i)
    assert H==H[::-1] and F==F[::-1]
    return S+[F],H

def gamma(H):
    d=len(H)-1; g=[]
    for i in range(d//2+1):
        g.append(H[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g

def primitive(p):
    while p and not p[-1]: p.pop()
    if not p: return p
    c=gcd(*p)
    return [t//c for t in p] if c!=1 else p

def negcount(p):
    if len(p)<2: return 0
    ss=[primitive(list(p))]
    ss.append(primitive([i*a for i,a in enumerate(ss[0]) if i]))
    while len(ss[-1])>1:
        p=ss[-2].copy(); q=ss[-1]
        while len(p)>=len(q):
            a=abs(q[-1]); b=p[-1]*(1 if q[-1]>0 else -1); d=len(p)-len(q)
            p=primitive([a*v-(b*q[i-d] if i>=d else 0) for i,v in enumerate(p)])
        if not p: break
        ss.append([-v for v in p])
    def var(seq):
        seq=[v>0 for v in seq if v]
        return sum(a!=b for a,b in zip(seq,seq[1:]))
    return (var([p[-1]*(-1)**(len(p)-1) for p in ss])-var([p[0] for p in ss])
            + (negcount(ss[-1]) if len(ss[-1])>1 else 0))

def cert(g):
    assert min(g)>0
    m=len(g)-1
    exps=set()
    for i in range(1,m):
        e=(g[i-1].bit_length()-g[i+1].bit_length())//2
        exps.update(range(e-3,e+4))
    sig=1; steps=[]
    for e in sorted(exps):
        # sign of gamma(-2^e), using integers only
        val=sum(((-1)**j*v) << (j*e if e>=0 else (j-m)*e) for j,v in enumerate(g))
        if val*sig<0: steps.append(e); sig=-sig
    if sig!=(-1)**m: steps.append("+infinity")
    if len(steps)==m: return m,steps
    return negcount(g),"Sturm"

Q=2**120
S,H=fiber(pgrows(4,256),8,Q,[(6,8)],9)
g=gamma(H)
print("Recalculated previous candidate: endpoint and next coefficient (bit length, leading 16 bits):",
      [(v.bit_length(),v>>(v.bit_length()-16)) for v in H[:2]])
print("Gamma coefficient bit lengths:",[v.bit_length() for v in g])
print("Exact negative roots of degree-four gamma and certificate:",cert(g),flush=True)
if cert(g)[0]<4:
    for e in [1,2,3,4,6,8,12,24,48,120]:
        for s in [a for a in range(1,9) if e%a==0]:
            for t in [a for a in range(1,5) if e%a==0]:
                H=fiber(pgrows(4,2**s),8,2**e,[(6,2**t)],9)[1];g=gamma(H)
                if cert(g)[0]<4:
                    print("smaller",e,s,t,"g",g,"exact count",negcount(g));raise SystemExit
    raise SystemExit

rng=random.Random(434221); start=time.time(); n=0; fallback=0
while time.time()-start<120 and n<15000:
    d=rng.randint(1,8); j=rng.randint(0,d); e=rng.choice([6,12,24,36,60])
    div=[i for i in range(e+1) if i==0 or e%i==0]
    s=2**rng.choice(div); A=pgrows(j,s)
    desc=("pg",j,s)
    if j>2 and rng.random()<0.45:
        d0=rng.randint(1,j-1);j0=rng.randint(0,d0)
        t0=2**rng.choice(div)
        A,_=fiber(pgrows(j0,s),d0,2**e,[(j-d0,t0)],j)
        desc=("fiber",j0,s,d0,e,j-d0,t0)
    B=[(rng.randint(1,5),2**rng.choice(div)) for _ in range(rng.randint(1,3))]
    lim=min(15,d+sum(z for z,_ in B))
    if lim<5:continue
    r=rng.randint(5,lim)
    H=fiber(A,d,2**e,B,r)[1]
    g=gamma(H); v,method=cert(g); n+=1;fallback+=(method=="Sturm")
    if v!=len(g)-1:
        c=gcd(*g)
        print("Exact counterexample",desc,d,e,B,r,"negative roots",v,"primitive gamma",[z//c for z in g],"common factor",c)
        break
print("Additional exact cases",n,"of which Sturm",fallback)
```
