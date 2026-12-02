```python
from itertools import product
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic
import numpy as np

# Test full-plane/line-plus-point words uniformly in the field size, not
# just at the sampled prime powers. Try all words through five layers.
start = monotonic()
depth = 5
K = 3*depth+2
words = [w for l in range(1,depth+1) for w in product("PH",repeat=l)]
def rank(w,s):
    return 3*len(w)+(0 if s=="Z" else 2)

def interpolate(vals):
    # Recover monomial coefficients of an integer polynomial from 0,1,...
    out = [0]*len(vals)
    falling = [1]
    row = vals[:]
    for j in range(len(vals)):
        v,rem = divmod(row[0],factorial(j))
        assert rem==0
        for i,c in enumerate(falling):
            out[i] += v*c
        falling = [a-j*b for a,b in zip([0]+falling,falling+[0])]
        row = [b-a for a,b in zip(row,row[1:])]
    return tuple(out)

@cache
def gammas(q):
    ga = [[1]]
    for m in range(1,K+1):
        ga.append([1]+[ga[m-1][a-1]+q**a*ga[m-1][a] for a in range(1,m)]+[1])
    N=q*q+q+1
    prof = {"P":(N,N,(q+1)*N),"H":(q+2,q+2,3*(q+1))}
    flags = [(1,), (2,), (3,), (1,2), (1,3), (2,3), (1,2,3)]
    coupling = {(e,t,a):ga[t][a]*q**(e*(t-a))
                for e in range(1,4) for t in range(K-2) for a in range(t+1)}
    vals = {(w,s):[] for w in words for s in ("Z",0,1,2,"all")}
    for z in range((K-1)//2+1):
        u=[1,1]
        for j in range(2,K+1):
            u.append(u[-1]-z*u[-2])
        Q=[(-1)**j*v for j,v in enumerate(u)]
        G={}
        for J in flags:
            e=J[-1]
            row=[]
            for t in range(K-2):
                v=-Q[t+e] if len(J)==1 else 0
                v-=sum(coupling[e,t,a]*row[a]*Q[t-a] for a in range(t))
                if len(J)>1:
                    d=J[-2]
                    prev=G[J[:-1]]
                    v-=sum(coupling[d,t,a]*prev[a]*Q[t-a+e-d] for a in range(t+1))
                row.append(v)
            G[J]=row
        M={}
        for letter,(n,L,I) in prof.items():
            B=[[0]*(K-2) for e in range(4)]
            for J,c in zip(flags,(n,L,1,I,n,L,I)):
                for t,v in enumerate(G[J]):
                    B[J[-1]][t]+=c*v
            mat=[]
            for m in range(K-2):
                row=[0]*(m+4)
                row[-1]=1
                for e in range(1,4):
                    for t in range(m+1):
                        row[m+3-t-e]+=coupling[e,m,t]*B[e][t]
                mat.append(row)
            M[letter]=mat
        state={():[0]+[(-1)**(m+1)*u[m-1] for m in range(1,K+1)]}
        for w in words:
            old=state[w[1:]]
            h=[sum(a*b for a,b in zip(row,old)) for row in M[w[0]][:len(old)-3]]
            state[w]=h
            for s,v in zip(("Z",0,1,2,"all"),(h[0],h[2],h[2]+h[1],
                    h[2]+2*h[1]+(1+z)*h[0],h[2]+(q+1)*h[1]+(q+z)*h[0])):
                if z<=(rank(w,s)-1)//2:
                    vals[w,s].append(v)
    return {key:interpolate(v) for key,v in vals.items()}

assert gammas(2)[tuple("HPH"),0]==(8875584075595776,189212979098381312,
    1054293154983786560,1748919437668136120,735467876103413628,35490691022131980)

@cache
def guide(q,w,s):
    a=gammas(q)[w,s]
    c=[v*q**i for i,v in enumerate(a)]
    mx=max(c)
    roots=np.roots([v/mx for v in reversed(c)])
    return sorted(-float(v.real)*q for v in roots)

def at(a,p,b):
    v=a[-1]
    den=1
    for c in reversed(a[:-1]):
        den*=b
        v=c*den-p*v
    return v

def candidates(qs,w,seeds,i):
    # Candidate cut -(p/b)*q^j in the i-th gap from zero.
    for j in (0,1,2):
        lo=max(guide(q,w,s)[i-1]/q**j for q in qs for s in seeds)
        hi=min(guide(q,w,s)[i]/q**j for q in qs for s in seeds)
        if not (0<lo<hi):
            continue
        seen=set()
        for v in ((lo*hi)**0.5,(lo+hi)/2,(3*lo+hi)/4,(lo+3*hi)/4):
            for bound in (8,64,1024,1<<24):
                frac=Fraction(v).limit_denominator(bound)
                if lo<float(frac)<hi and frac not in seen:
                    seen.add(frac)
                    yield (j,frac)

def newton_positive(values):
    while values:
        if values[0]<0:
            return False
        values=[b-a for a,b in zip(values,values[1:])]
    return True

def passes(w,seeds,q0,i,j,f,unbounded):
    # For q a prime power, each gamma coefficient counts a subset of the
    # ambient full flags. It is polynomial in q by transfer, hence of
    # degree <= binom(r,2), also when extrapolated to non-field integers.
    r=rank(w,seeds[0])
    d=(r-1)//2
    D=comb(r,2)+j*d
    for s in seeds:
        values=[(-1)**i*at(gammas(q)[w,s],f.numerator*q**j,f.denominator)
                for q in range(q0,q0+(D+1 if unbounded else 1))]
        if values[0]<=0 or (unbounded and not newton_positive(values)):
            return False
    return True

def getcuts(w,seeds,q0,unbounded):
    d=(rank(w,seeds[0])-1)//2
    qs=(q0,2*q0,256,1<<20) if unbounded else (q0,)
    chosen=[]
    for i in range(1,d):
        for j,f in candidates(qs,w,seeds,i):
            if chosen:
                k,g=chosen[-1]
                if (unbounded and j<k) or g*q0**k>=f*q0**j:
                    continue
            if passes(w,seeds,q0,i,j,f,unbounded):
                chosen.append((j,f))
                break
        else:
            return None
    return chosen

def prove(w,seeds):
    for q0 in (2,3,4,6,8,12,16,24,32,48,64):
        if monotonic()-start>265:
            return None
        cuts=getcuts(w,seeds,q0,True)
        if cuts is None:
            continue
        if all(getcuts(w,seeds,q,False) is not None for q in range(2,q0)):
            return q0,cuts
    return None

tot=0
for l in range(1,depth+1):
    successes=0
    missed=[]
    starts=[]
    for w in (w for w in words if len(w)==l):
        if monotonic()-start>265:
            break
        for seeds in (("Z",),(0,1,2,"all")):
            cert=prove(w,seeds)
            if cert is None and len(seeds)>1:
                parts=[prove(w,t) for t in ((0,),(1,),(2,"all"))]
                if all(p is not None for p in parts):
                    cert=(max(p[0] for p in parts),"separate seed groups")
            if cert is None:
                missed.append(("".join(w),seeds))
            else:
                successes+=1
                starts.append(cert[0])
                if w==tuple("HPH") or (w==tuple("HPHPH") and len(seeds)>1):
                    print("sample: word, seed group, first infinite-range q, cuts (power,multiplier)",
                          "".join(w),seeds,cert,flush=True)
    tot+=successes
    print("depth",l,"certified word/seed-groups",successes,"of",2**(l+1),
          "largest start",max(starts,default=None),"missed",missed,
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>265:
        break
print("total certified groups",tot,flush=True)
```
