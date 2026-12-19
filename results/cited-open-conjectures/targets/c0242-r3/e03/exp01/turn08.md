```python
from pathlib import Path
from time import monotonic
import numpy as np
from sympy import primerange

ns = (8226,8227,8228,8194,8229,8196,8206,8207,8246)
saved = Path.cwd() / "vzg_center_experiment_7.py"
print("previous experiment module available:", saved.is_file(), flush=True)

if saved.is_file():
    import importlib.util
    spec = importlib.util.spec_from_file_location("center_experiment", saved)
    exp = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(exp)
    deadline = monotonic()+265
    for n in ns:
        if monotonic()>deadline: break
        exp.solve(n,n-7753,3907,min(deadline,monotonic()+52),verbose=(n==8226))
else:
    # Self-contained two-front continuation. Use several primes together when they
    # fit, and retain every ternary extension, not just the predicted continuation.
    def ternary(w,p):
        x=y=np.zeros(1,np.int32)
        for a,b in w:
            x=np.concatenate((x,(x+a)%p,(x-a)%p))
            y=np.concatenate((y,(y+b)%p,(y-b)%p))
        return x,y

    def weights(n,p,I):
        r,h=divmod(n,p)
        ts=[min(k%p,h-k%p) for k in I if k%p<=h]
        B=[1]
        for u in range(max(ts,default=0)):
            B.append(-B[-1]*(h-u)*pow(u+1,-1,p)%p)
        W=[]
        for k in I:
            i,u=divmod(k,p)
            if u>h: W.append((0,0));continue
            t=min(u,h-u)
            v=B[t]*(1-2*((u-t)&1))*(-r if i==1 else 1)
            x=2*k-n
            a=v*pow(x,1-n%2,p)%p
            W.append((a,a*x*x%p))
        return W

    def mask(n,H,C,ps):
        h=max([H]+[n%p for p in ps])
        c=min([C]+[p for p in ps if p<=n//2])
        I=list(range(H+1,min(C,h+1)))+list(range(max(h+1,c),C))
        return I,h,c

    def forced(n,H,C,ps):
        I,h,c=mask(n,H,C,ps)
        m=len(I)
        assert 0<m<=25
        W={p:np.array(weights(n,p,I),np.int32) for p in ps}
        p=max(ps,key=lambda p:np.count_nonzero(W[p].any(1)))
        g=m//2
        x,y=ternary(W[p][:g],p)
        key=x*p+y; perm=np.argsort(key); key=key[perm]
        x,y=ternary(W[p][g:],p)
        O=[np.zeros(m,np.int8)]
        if n not in (8194,8246):
            O.append(np.array([int(k<=h) for k in I],np.int8))
        if n%2==0:
            O.append(np.array([1-2*(k%2) if k<=h else 0 for k in I],np.int8))
        diff=np.zeros(m,bool)
        for o in O:
            targets={v:(o@w)%v for v,w in W.items()}
            a,b=targets[p]
            found=False
            for st in range(0,len(x),80000):
                sl=slice(st,st+80000)
                want=((a-x[sl])%p)*p+(b-y[sl])%p
                lo=key.searchsorted(want)
                ct=key.searchsorted(want,'right')-lo
                ix=np.flatnonzero(ct); counts=ct[ix]; N=int(counts.sum())
                if N>250000: return None
                if not N: continue
                ri=st+np.repeat(ix,counts)
                li=perm[np.repeat(lo[ix],counts)+np.arange(N)-np.repeat(counts.cumsum()-counts,counts)]
                A=np.empty((N,m),np.int8)
                for l,r,code in [(0,g,li),(g,m,ri)]:
                    for j in range(l,r):
                        A[:,j]=np.array([0,1,-1],np.int8)[code%3];code//=3
                for v in ps:
                    if v!=p:
                        A=A[((A@W[v])%v==targets[v]).all(1)]
                if len(A):
                    found |= bool((A==o).all(1).any())
                    diff |= (A!=o).any(0)
            assert found
        return I,h,c,diff

    def solve(n,stop):
        H,C=n-7753,3907
        pr=list(map(int,primerange(n//3+1,n+1)))
        it=0
        while H+1<C and monotonic()<stop:
            ep=[p for p in reversed(pr) if p>n//2 and n-p>H][:5]
            cp=[p for p in reversed(pr) if p<=n//2 and (p<C or n-2*p>H)][:6]
            options=[]
            for e in range(len(ep)+1):
                for b in range(len(cp)+1):
                    ps=ep[:e]+cp[:b]
                    if not ps:continue
                    I,h,c=mask(n,H,C,ps); m=len(I)
                    if m<=25:
                        options.append((3**((m+1)//2)/(1+len(ps))**2/m,-len(ps),ps))
            progressed=False
            for _,__,ps in sorted(options):
                if monotonic()>stop: break
                res=forced(n,H,C,ps)
                if res is None:continue
                I,h,c,diff=res
                exceptions={i for i,d in zip(I,diff) if d}
                hh,cc=H,C
                while hh<min(h,C-1) and hh+1 not in exceptions: hh+=1
                while cc>max(c,H+1) and cc-1 not in exceptions: cc-=1
                if hh==H and cc==C: continue
                H,C=hh,cc;it+=1;progressed=True;break
            if not progressed:break
        print(n,"D template certified end through",H,"zero from",C,
              "steps",it,"next prefix prime gaps",[(p,n-H-p) for p in ep],
              "next center primes",cp,"clock",monotonic()>=stop,flush=True)
    end=monotonic()+260
    for n in ns:
        if monotonic()>end: break
        solve(n,min(end,monotonic()+27))
```
