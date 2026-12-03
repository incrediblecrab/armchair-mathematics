```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
from collections import Counter
import numpy as np

# Classify every non-comet within 5 G_n by the least number of leaf
# relocations needed, not just by the presentation that generated it.
T = 1 << 144
T2 = T*T

def broom(h,k):
    d = h-1-k
    return tuple([-1]+list(range(d))+[0]*k), d

def floorroot(par, last_weight_squared=1):
    def above(x):
        N=[x]*len(par); D=[1]*len(par)
        for i in range(len(par)-1,0,-1):
            if N[i]<=0: return False
            a=par[i]
            w=last_weight_squared if i==len(par)-1 else 1
            N[a],D[a]=N[a]*N[i]-w*T2*D[a]*D[i],D[a]*N[i]
        return N[0]>0
    l,u=0,len(par)*T
    while u-l>1:
        m=(l+u)//2
        if above(m): u=m
        else: l=m
    return l

def upper_ok(par,x):
    d=[x]*len(par)
    for i in range(len(par)-1,0,-1):
        if d[i]<=0: return False
        d[par[i]]-=(T2+d[i]-1)//d[i]
    return d[0]>0

def remaining(par,x):
    d=[x]*len(par); sub=[0]*len(par)
    for i in range(len(par)-1,0,-1):
        assert d[i]>0
        sub[i]=T2//d[i]
        d[par[i]]-=sub[i]
    for i in range(1,len(par)):
        z=d[par[i]]+sub[i]
        assert z>0
        d[i]-=T2//z
    return [i for i in range(len(par)) if x*d[i]>=2*T2]

def presentations(h):
    high={27:(9,10),28:(9,10,11),29:(9,10,11),30:(10,11),
          31:(10,11),32:(10,11),33:(11,),34:(11,)}
    for e in ((1,) if h>=27 else (1,2,3)):
        for b in (high[h] if h>=27 else range(1,h-e-1)):
            D=h-e-b; m=h-e
            par=[-1]+list(range(D))+[0]*(b-1)
            dep=[0]+list(range(1,D+1))+[1]*(b-1)
            def grow(first,used):
                if len(par)==h:
                    yield b,D,tuple(par[m:]),tuple(par)
                    return
                for a in range(first,len(par)):
                    if dep[a]>=D or D+used+1<a<m: continue
                    par.append(a); dep.append(dep[a]+1)
                    yield from grow(a,max(used,a-D) if D<a<m else used)
                    dep.pop();par.pop()
            yield from grow(1,0)

def is_broom(par):
    deg=[1]*len(par); deg[0]=0
    for a in par[1:]:deg[a]+=1
    big=[i for i,d in enumerate(deg) if d>=3]
    if len(big)!=1:return not big
    w,=big
    return (sum(deg[i]>1 for i in range(1,len(par)) if par[i]==w)
            +int(w!=0 and deg[par[w]]>1))<=1

def identify(par,a):
    adj=[[] for _ in par]
    for i,w in enumerate(par[1:],1):
        adj[w].append(i);adj[i].append(w)
    def code(v,p):
        return "("+ "".join(sorted(code(w,v) for w in adj[v] if w!=p))+")"
    def height(v,p):
        return max((1+height(w,v) for w in adj[v] if w!=p),default=0)
    # A largest broom skeleton based at w contains deg(w)+ecc(w)
    # vertices. Its complement can be added in parent-before-child order.
    return code(a,-1),len(par)-max(len(adj[w])+height(w,-1) for w in range(len(par)))

all_rows=[]
for h in range(15,35):
    bench=[]
    for k in range(h):
        par,d=broom(h,k)
        di=floorroot(par+(d,),2)-floorroot(par)
        bench.append((di-1,di+1,k))
    bench.sort()
    gl,gu,k0=bench[0]
    assert gu<bench[1][0]
    ix=np.arange(1,h)
    seen=set();rows=[]
    for b,D,extra,par in presentations(h):
        if is_broom(par):continue
        A=np.zeros((h,h))
        A[ix,par[1:]]=A[par[1:],ix]=1
        g=int(float(np.linalg.eigvalsh(A)[-1])*T)
        step=max(1,gu//8192)
        u=g+step
        while not upper_ok(par,u):
            step*=2;u=g+step
        cand=remaining(par,u+5*gu)
        if not cand:continue
        r=floorroot(par)
        for a in remaining(par,r+1+5*gu):
            key,emin=identify(par,a)
            if key in seen:continue
            seen.add(key)
            di=floorroot(par+(a,),2)-r
            if di-1>5*gu:continue
            assert di+1<5*gl
            row=((di-1)*10**9//gu,-(-(di+1)*10**9//gl),h,k0,emin,b,D,extra,a)
            rows.append(row)
    all_rows.extend(rows)
    print("n",2*h+1,"distinct rooted non-comets below 5 G:",len(rows),
          "minimum in billionths:",min(rows)[:2] if rows else None,flush=True)
print("counts by minimum relocations:",sorted(Counter(x[4] for x in all_rows).items()))
print("ratio brackets / 10^9, h, k*, minimum relocations, b, D, extras, a:")
for row in sorted(all_rows): print(row)
```
