```python
from pathlib import Path
import sys, time, pickle, random
work = Path("/tmp/schett_gap_5rhnb3k_")
sys.path.insert(0, str(work))
src = r'''
import math
from collections import Counter
import numpy as np
from gap import initial, insert, ix, gamma, counts

def sign_at(g, v):
    # Sign of G(-v), using the exact rational represented by v.
    a,b = v.as_integer_ratio()
    z = g[-1]
    bp = 1
    for c in reversed(g[:-1]):
        bp *= b
        z = c*bp-a*z
    return (z>0)-(z<0)

def dyadic(x):
    m,e = math.frexp(x)
    return math.ldexp(round(m*2**32), e-32)

def check(g, logs):
    # Exact disjoint brackets certify both reality and the numerical gap ranking.
    q=len(g)-1
    if len(logs)!=q or not all(math.isfinite(x) and abs(x)<690 for x in logs):
        return False
    last=0
    for k,l in enumerate(logs):
        v=math.exp(l)
        a,b=dyadic(v*(1-2e-6)),dyadic(v*(1+2e-6))
        if not (last<a<b) or sign_at(g,a)!=(-1)**k or sign_at(g,b)!=(-1)**(k+1):
            return False
        last=b
    return True

def graeffe(g):
    q=len(g)-1
    return [v*v+2*sum((-1 if j&1 else 1)*g[k-j]*g[k+j]
                        for j in range(1,min(k,q-k)+1)) for k,v in enumerate(g)]

def isolate(g):
    import sympy as sp
    from fractions import Fraction
    x=sp.Symbol("x")
    P=sp.Poly.from_list(list(reversed(g)),x,domain=sp.ZZ)
    intervals=P.intervals()
    if sum(m for _,m in intervals)!=P.degree():
        return None, "suspect"
    logs=[]
    for (lo,hi),m in reversed(intervals):
        a,b=Fraction(-hi),Fraction(-lo)
        if a!=b:
            # Refine the simple root of the square-free part, even for an even
            # multiplicity in G. The built-in returns exact rational bounds.
            sq=P.sqf_part()
            eps=(abs(lo) if hi==0 else abs(hi))/10**9
            lo,hi=sq.refine_root(lo,hi,eps=eps)
            while hi==0 or abs(lo-hi)>abs(hi)/10**7:
                lo,hi=sq.refine_root(lo,hi,steps=8)
            a,b=Fraction(-hi),Fraction(-lo)
        logs += [math.log(float((a+b)/2))]*m
    return logs,"isolation"

def rootlogs(g):
    q=len(g)-1
    if q==0:
        return [],"constant"
    if q==1:
        return [math.log(g[0])-math.log(g[1])],"linear"
    lg=np.array([math.log(v) if v else -np.inf for v in g])
    scale=(lg[0]-lg[-1])/q
    a=lg+scale*np.arange(q+1)
    w=np.exp(a-np.max(a))
    for rev in (False,True):
        rr=np.roots(w if rev else w[::-1])
        if np.all((rr.imag==0)&(rr.real<0)):
            z=np.log(-rr.real)
            logs=sorted(scale-z if rev else scale+z)
            if check(g,logs):
                return logs,"reverse" if rev else "forward"
    v=g
    for j in range(1,8):
        v=graeffe(v)
        if min(v)<=0:
            break
        if j>=4:
            logs=[(math.log(a)-math.log(b))/(2**j) for a,b in zip(v,v[1:])]
            if check(g,logs):
                return logs,"graeffe"+str(j)
    return isolate(g)

def run(p):
    n=0
    f=initial()
    for r in p:
        f=insert(f,n,r)
        n+=r
    return scan(p,f)

def scan(p,f):
    assert sum(f)==counts(p),p
    h=sum(p)//2
    rows=[]
    for i in range(1,h):
        d=h-i
        a=ix(h,i,0)
        g=gamma(list(f[a:a+d+1]))
        if not g:
            continue
        k=0
        while not g[k]:
            k+=1
        logs,how=rootlogs(g[k:])
        if logs is None:
            rows.append((i,d,len(g)-1,k,how,None,None))
            continue
        gap,j=min(((b-a,j) for j,(a,b) in enumerate(zip(logs,logs[1:]))),
                  default=(None,None))
        rows.append((i,d,len(g)-1,k,how,gap,j))
    return rows

def random_profile(rng,lo=40,hi=96):
    # Exact total, with clustered, alternating and freely mixed block orders.
    N=rng.randint(lo,hi)
    mode=rng.randrange(4)
    prob=rng.choice([.12,.25,.45,.65,.82])
    parts=[]
    last=False
    while N:
        large=(rng.random()<prob if mode<2 else
               (not last if mode==2 else (last if rng.random()<.78 else not last)))
        large=large and N>=8
        r=rng.randint(8,min(25,N)) if large else rng.randint(1,min(3,N))
        parts.append(r)
        N-=r
        last=large
    if mode==1:
        rng.shuffle(parts)
    if not any(r>=8 for r in parts) or not any(r<=3 for r in parts):
        return random_profile(rng,lo,hi)
    return tuple(parts)

def summary(db):
    methods=Counter()
    best={}
    bad=[]
    for p,rows in db.items():
        for i,d,q,k,how,gap,j in rows:
            methods[how]+=1
            if how=="suspect":
                bad.append((p,i))
            if gap is not None and (q not in best or gap<best[q][0]):
                best[q]=(gap,p,i,j)
    print("profiles",len(db),"rows",sum(methods.values()),"certification",dict(methods),
          "suspects",bad[:8])
    print("per-degree minimum log gaps",
          [(q,round(v[0],6)) for q,v in sorted(best.items())])
    if best:
        q=min(best,key=lambda q:best[q][0])
        print("closest",q,best[q])
    return best
'''
(work/"scan.py").write_text(src)
from scan import run, random_profile, summary
rng=random.Random(510137)
db={}
start=time.monotonic()
while len(db)<280 and time.monotonic()-start<180:
    p=random_profile(rng)
    if p not in db:
        db[p]=run(p)
        if any(row[4]=="suspect" for row in db[p]):
            break
with (work/"prefix.pkl").open("wb") as f:
    pickle.dump(db,f)
summary(db)
print("elapsed",round(time.monotonic()-start,2))
```
