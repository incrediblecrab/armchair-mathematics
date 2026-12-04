```python
from math import comb
from time import monotonic
from functools import lru_cache
import numpy as np
from sympy import primerange

# Exact Boolean boundary states from turn 2: (n, last end index, first center index).
starts = [(8226,80,4073),(8227,81,4073),(8228,82,4073),(8194,96,4049),
          (8229,83,4073),(8196,50,4073),(8206,60,4073),(8207,96,4057),
          (8246,100,4073)]
class Limit(Exception):
    pass

@lru_cache(None)
def support(m):
    a=np.zeros(1,np.int32)
    for i in range(m):
        a=np.concatenate((a,a+(1<<i),a+(1<<i)))
    return a

def table(V,p):
    x=y=np.zeros(1,np.int32)
    for a,b in V:
        x=np.concatenate((x,(x+a)%p,(x-a)%p))
        y=np.concatenate((y,(y+b)%p,(y-b)%p))
    return x,y

def matcher(V,p):
    m=len(V); g=m//2
    x,y=table(V[:g],p)
    a,b=table(V[g:],p)
    key=a*p+b
    perm=np.argsort(key,kind="stable")
    key=key[perm]
    cache={}
    def match(t,u):
        if (t,u) in cache: return cache[t,u]
        want=((t-x)%p)*p+(u-y)%p
        lo=key.searchsorted(want); ct=key.searchsorted(want,'right')-lo
        N=int(ct.sum())
        if N>90000: raise Limit("single-moment-pair matches "+str(N))
        ix=np.flatnonzero(ct); c=ct[ix]; i=np.repeat(ix,c)
        j=perm[lo[i]+np.arange(N)-np.repeat(c.cumsum()-c,c)]
        mask=support(g)[i] | (support(m-g)[j]<<g)
        code=i.astype(np.int64)+3**g*j
        cache[t,u]=mask,code
        return mask,code
    return match

def decode(code,m):
    out=[]
    for _ in range(m):
        out.append((0,1,-1)[code%3]); code//=3
    return out

def coeff(n,p):
    r,h=divmod(n,p)
    L=n//2+1
    k=list(range(h+1))
    v=[1]
    for u in range(h):
        v.append((-v[-1]*(h-u)*pow(u+1,-1,p))%p)
    if r==2:
        extra=list(range(p,L))
        v+= [(-2*v[i-p])%p for i in extra]
        k+=extra
    k=np.array(k,dtype=np.int32); v=np.array(v,dtype=np.int64)
    x=(2*k.astype(np.int64)-n)%p
    vd=v*(x if n%2==0 else 1)%p
    vs=v*(x if n%2 else 1)%p*np.where(2*k==n,1,2)%p
    wd=np.column_stack((vd,vd*x*x%p)).astype(np.int32)
    ws=np.column_stack((vs,vs*x*x%p)).astype(np.int32)
    return k,wd,ws

def run(n,H,C,secs):
    stop=monotonic()+secs; L=n//2+1
    k=np.arange(H+1)
    patterns=[(0,1),(0,-1)]
    if n not in (8194,8246): patterns += [(1,0),(-1,0)]
    z=(-1)**k
    patterns+= [(z,0),(-z,0)] if n%2==0 else [(0,z),(0,-z)]
    P=[]
    for d,s in patterns:
        for mid in [-1,1]:
            row=np.zeros((2,L),np.int8)
            row[0,:H+1]=d; row[1,:H+1]=s; row[1,C:]=mid
            P.append(row)
    P=np.stack(P)
    todo=set(map(int,primerange(n//3+1,n+1)))
    stats=[0,0]; maxrows=len(P); endpoints=(H,C); fails=[]
    while todo:
        if monotonic()>stop: break
        def size(p):
            r,h=divmod(n,p)
            return max(0,min(h,C-1)-H)+ (max(0,C-max(H+1,p)) if r==2 else 0)
        opts=sorted(todo,key=lambda p:(size(p),n%p,-p))
        fails=[]
        for p in opts:
            m=size(p)
            if m>23 or monotonic()>stop: break
            idx,wd,ws=coeff(n,p)
            new=(idx>H)&(idx<C)
            assert int(new.sum())==m
            I=idx[new]
            td=(-(P[:,0,idx]@wd))%p
            ts=(-(P[:,1,idx]@ws))%p
            if m==0:
                out=P[(td==0).all(axis=1)&(ts==0).all(axis=1)]
            else:
                dmatch=matcher(wd[new],p); smatch=matcher(ws[new],p)
                out=[]; full=(1<<m)-1
                try:
                    for row,(a,b),(c,d) in zip(P,td,ts):
                        dm,dc=dmatch(int(a),int(b)); sm,sc=smatch(int(c),int(d))
                        order=np.argsort(sm); sk=sm[order]
                        lo=sk.searchsorted(full^dm); hi=sk.searchsorted(full^dm,'right')
                        if len(out)+int((hi-lo).sum())>3000: raise Limit("Boolean row cap")
                        for i in np.flatnonzero(hi>lo):
                            for j in order[lo[i]:hi[i]]:
                                q=row.copy()
                                q[0,I]=decode(int(dc[i]),m); q[1,I]=decode(int(sc[j]),m)
                                out.append(q)
                    out=np.stack(out) if out else np.empty((0,2,L),np.int8)
                except Limit as e:
                    fails.append((p,m,str(e)))
                    continue
            assert len(out)>=2  # both globally constant profiles
            P=out
            r,h=divmod(n,p)
            H=max(H,h)
            if r==2: C=min(C,p)
            todo.remove(p); stats[r-1]+=1; maxrows=max(maxrows,len(P))
            break
        else:
            break
        if p in todo: break
        if H+1>=C:
            b=1
            moments=[[0]*4 for _ in P]
            for i in range(n+1):
                k=min(i,n-i)
                F=(1+P[:,1,k]+(P[:,0,k] if i==k else -P[:,0,k]))//2
                for a in np.flatnonzero(F):
                    for j in range(4): moments[a][j]+=(-1)**i*b*i**j
                b=b*(n-i)//(i+1)
            passed=[]
            for row,M in zip(P,moments):
                if not any(M) and np.any(row[0]):
                    passed.append(row.tolist())
            print("FULL",n,"rows",len(P),"exact nonpalindromic solutions",passed,flush=True)
            return
    opts=sorted(todo,key=lambda p:(size(p),n%p,-p))
    D=P[:,0]; S=P[:,1]
    reg=np.ones(len(P),dtype=bool)
    for arr in (D,S):
        reg&=(arr[:,2:H+1]==arr[:,:H-1]).all(axis=1)
        reg&=(arr[:,C+1:]==arr[:,C:-1]).all(axis=1)
    print(n,"initial",endpoints,"reached",(H,C),"events",stats,"rows",len(P),
          "regular",int(reg.sum()),"peak",maxrows,
          "next [(p,new pairs)]",[(p,size(p)) for p in opts[:5]],"limited",fails[:3],
          "time limited",monotonic()>stop,flush=True)

for args in starts:
    run(*args,secs=26)
```
