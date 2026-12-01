```python
from functools import cache
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

@cache
def gb(n,k,q):
    return 1 if k in (0,n) else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

@cache
def H(n,q):
    if n==0: return (1,)
    h=[q**comb(n,2)]+[0]*(n-1)
    for k in range(n-1):
        a=gb(n,k,q)*q**comb(n-k,2)
        for i,b in enumerate(H(k,q)):
            for j in range(1,n-k): h[i+j]+=a*b
    return tuple(h)

def G(n,q):
    g=[]
    for i in range((n-1)//2+1):
        g.append(H(n,q)[i]-sum(a*comb(n-1-2*j,i-j) for j,a in enumerate(g)))
    return (g+[0]*3)[:3]

def signatures(q):
    L=([sum(1<<(q*i+j) for j in range(q)) for i in range(q)]
       +[sum(1<<(q*i+(a*i+b)%q) for i in range(q)) for a,b in product(range(q),repeat=2)])
    reps={}
    def insert(mask):
        p=mask.bit_count()
        occ=[(mask&h).bit_count() for h in L]
        e=occ.count(0)
        s=(q*q-p,e,e+occ.count(1),-int(not p),
           2 if not p else 1 if p==1 else 1-p if max(occ)==p else 0)
        reps.setdefault(s,mask)
    for k in range(q+1):
        insert((1<<k)-1)
        insert((1<<(q*k))-1)
        insert(sum(1<<(q*i+i*i%q) for i in range(k)))
    if q==5:
        # Every spanning set can be moved affinely to contain this triangle.
        # For a disjoint union of two masks, merge empty/singleton line bitsets.
        tri=3|(1<<q)
        free=[1<<i for i in range(q*q) if not tri&(1<<i)]
        def pieces(bits,start):
            masks=[start]
            for z in bits: masks += [a|z for a in masks]
            out=[]
            for a in masks:
                empty=single=0
                for i,h in enumerate(L):
                    n=(a&h).bit_count()
                    if n==0: empty|=1<<i
                    elif n==1: single|=1<<i
                out.append((a,a.bit_count(),empty,single))
            return out
        left=pieces(free[:11],tri); right=pieces(free[11:],0)
        for a,p,e1,s1 in left:
            for b,k,e2,s2 in right:
                e=(e1&e2).bit_count()
                one=((e1&s2)|(s1&e2)).bit_count()
                reps.setdefault((25-p-k,e,e+one,0,0),a|b)
    return reps

def add(a,b,m=1): return tuple(x+m*y for x,y in zip(a,b))
def scale(a,m): return tuple(x*m for x in a)
def opt_line(h,step,N):
    A,B,C=h; a,b,c=step
    f0=(a*C+c*A)*B-2*b*A*C
    f1=2*a*c*B-b*(a*C+c*A)
    cand={0,N}
    if f1:
        n=(-f0)//f1
        cand.update(max(0,min(i,N)) for i in (n,n+1))
    out=[]
    for n in cand:
        h1=add(h,step,n); aa,bb,cc=h1
        out.append((F(4*aa*cc,bb*bb),n,h1))
    return max(out)

for q in (5,7,11,17,29,53,97):
    reps=signatures(q)
    D=(q-1)**3; N=q*(q+1)
    P,X,Y,Z=[G(i,q) for i in (6,5,4,3)]
    def at(m,e,b,c,d):
        return tuple(p-(q+1+D*m)*x+(1+D*e)*y-(1+D*b)*ty+D*c*z+D*d*tz
                     for p,x,y,ty,z,tz in zip(P,X,Y,[0]+Y,Z,[0]+Z))
    full=at(0,0,0,0,0); empty=at(q*q,N,N,-1,2); step=add(empty,full,-1)
    a,b,c=full; A,B,C=empty
    u=b*C-B*c; v=a*B-A*b; w=a*C-A*c
    data={s:at(*s) for s in reps}
    def slack(h): return w*h[1]-u*h[0]-v*h[2]
    assert all(slack(h)>=0 for h in data.values())
    baseline=opt_line(scale(full,D),step,D)
    best=(baseline[0],baseline[1],0,None,baseline[2])
    for s,h in data.items():
        if h in (full,empty): continue
        diff=add(h,full,-1)
        for k in (range(1,D+1) if q<=11 else (1,2,3,4,8,16,32)):
            R,n,h1=opt_line(add(scale(full,D),diff,k),step,D-k)
            if R>best[0]: best=R,n,k,s,h1
    R,n,k,s,h=best
    print("q",q,"types",len(reps),"all signatures" if q==5 else "structured signatures",
          "best empty/full n_empty",baseline[1],"strict improvement",R>baseline[0],
          "winner (empty,partial,signature,full)",(n,k,s,D-n-k),
          "R",R,"mask",None if s is None else reps[s],flush=True)

    # Any competitor of ratio >= R has S=wB-uA-vC <=
    # (w-sqrt(uvR))*B. Here sums use pure vertices without dividing by D.
    bmax=D*max(h[1] for h in data.values())
    rad=u*v*R.numerator*bmax**2
    den=R.denominator
    root=isqrt(rad//den)
    if root**2*den<rad: root+=1
    cap=w*bmax-root
    budget=sorted((slack(h),s) for s,h in data.items() if h not in (empty,full))
    eligible=[(cap//z,s) for z,s in budget if 0<z<=cap]
    print("positive-slack types in necessary budget",len(eligible),
          "maximum partial planes",min(D,eligible[0][0]) if eligible else 0,
          "first five (max copies,signature)",eligible[:5],flush=True)
```
