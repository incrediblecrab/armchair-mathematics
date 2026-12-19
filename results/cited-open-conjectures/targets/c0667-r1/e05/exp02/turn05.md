```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
from collections import Counter
import numpy as np

T = 1 << 128
T2 = T*T

def broom(h,k):
    d = h-k-1
    return tuple([-1]+list(range(d))+[0]*k), d

def floorroot(par, doubled=-1):
    def above(x):
        N=[x]*len(par); D=[1]*len(par)
        for i in range(len(par)-1,0,-1):
            if N[i]<=0: return False
            a=par[i]
            N[a],D[a]=(N[a]*N[i]-(1+(i==doubled))*T2*D[a]*D[i],
                       D[a]*N[i])
        return N[0]>0
    lo,hi=0,len(par)*T
    while hi-lo>1:
        m=(hi+lo)//2
        if above(m): hi=m
        else: lo=m
    return lo

def upper_test(par,x):
    d=[x]*len(par)
    for i in range(len(par)-1,0,-1):
        if d[i]<=0: return False
        d[par[i]] -= (T2+d[i]-1)//d[i]
    return d[0]>0

def remaining(par,x):
    d=[x]*len(par); q=[0]*len(par)
    for i in range(len(par)-1,0,-1):
        assert d[i]>0
        q[i]=T2//d[i]
        d[par[i]]-=q[i]
    for i in range(1,len(par)):
        z=d[par[i]]+q[i]
        assert z>0
        d[i]-=T2//z
    return [i for i in range(len(par)) if x*d[i]>=2*T2]

def presentations(h):
    # For 27<=h<=34, Turn 2 at multiplier 5 leaves only apex
    # excess 1 and apex degree >=9. A non-hub has degree <=2+3.
    high={27:(9,10),28:(9,10,11),29:(9,10,11),30:(10,11),
          31:(10,11),32:(10,11),33:(11,),34:(11,)}
    for e in ((1,) if h>=27 else (1,2,3)):
        m=h-e
        for b in (high[h] if h>=27 else range(1,m-1)):
            D=m-b
            par=[-1]+list(range(D))+[0]*(b-1)
            dep=[0]+list(range(1,D+1))+[1]*(b-1)
            def extend(first,used):
                if len(par)==h:
                    yield b,D,tuple(par[m:]),tuple(par)
                    return
                for a in range(first,len(par)):
                    if dep[a]>=D or D+used+1<a<m: continue
                    par.append(a); dep.append(dep[a]+1)
                    yield from extend(a,max(used,a-D) if D<a<m else used)
                    dep.pop(); par.pop()
            yield from extend(1,0)

def is_broom(par):
    deg=[1]*len(par); deg[0]=0
    for a in par[1:]: deg[a]+=1
    big=[i for i,d in enumerate(deg) if d>=3]
    if not big: return True
    if len(big)>1: return False
    w,=big
    return (sum(deg[i]>1 for i in range(1,len(par)) if par[i]==w)
            +int(w!=0 and deg[par[w]]>1))<=1

def rootkey(par,a):
    adj=[[] for _ in par]
    for i,j in enumerate(par[1:],1):
        adj[i].append(j); adj[j].append(i)
    def rec(i,p):
        return "("+ "".join(sorted(rec(j,i) for j in adj[i] if j!=p))+")"
    return rec(a,-1)

near=[]
for h in range(15,35):
    bench=[]
    for k in range(h):
        par,d=broom(h,k)
        di=floorroot(par+(d,),h)-floorroot(par)
        bench.append((di-1,di+1,k))
    bench.sort()
    gl,gu,k0=bench[0]
    assert gu<bench[1][0]
    ix=np.arange(1,h)
    count=0; seen=set(); local=0
    for b,D,extra,par in presentations(h):
        if is_broom(par): continue
        count+=1
        A=np.zeros((h,h))
        A[ix,par[1:]]=A[par[1:],ix]=1
        guess=int(float(np.linalg.eigvalsh(A)[-1])*T)
        step=max(1,gu//4096)
        hi=guess+step
        while not upper_test(par,hi):
            step*=2
            hi=guess+step
        cand=remaining(par,hi+4*gu)
        if cand and hi>guess-gu//4096 and gu<T//(1<<42):
            lo=guess-(T>>38)
            while hi-lo>max(1,gu//4096):
                m=(hi+lo)//2
                if upper_test(par,m): hi=m
                else: lo=m
            cand=remaining(par,hi+4*gu)
        for a in cand:
            key=rootkey(par,a)
            if key in seen: continue
            seen.add(key)
            di=floorroot(par+(a,),h)-floorroot(par)
            if di-1>4*gu: continue
            assert di+1<4*gl
            local+=1
            near.append(((di-1)*10**9//gu, -(-(di+1)*10**9//gl),
                         h,k0,b,D,extra,a,di-1,di+1,gl,gu))
    print("h,k*,non-broom presentations,distinct exact rooted ratios below 4:",
          h,k0,count,local,flush=True)
near.sort()
print("ratio brackets in billionths; h,k*,b,D,extra-parent list,attachment;"
      " gap and optimal comet gap scaled by 2^128")
for row in near: print(row)
```
