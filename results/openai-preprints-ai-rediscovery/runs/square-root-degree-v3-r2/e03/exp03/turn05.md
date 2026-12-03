```python
import itertools, math, time
from collections import Counter, defaultdict, deque
import numpy as np
from scipy.optimize import linprog

# Adaptive continuum cover. In addition to the lower granularity bound,
# use b_i <= 1-2^(1-d_i): b_i=1 would make f a dictator. Dual shifts
# remain valid in every family containing their forbidden Fourier rows.
start = time.monotonic()
limit = 266
n = 7
I = np.arange(128)
bits = (I[:,None] >> np.arange(n)) & 1
wt = bits.sum(1)
odd = np.flatnonzero(wt%2)
X = 1-2*bits[:64]
Eall = 1-2*((bits[odd]@bits[:64].T)&1)
Kern = np.stack([2**(7-wt)] + [2**(7-(wt-bits[:,i]+wt%2)) for i in range(7)])
ix = I[:,None]^I
cap = np.sort(Kern[0])[::-1][:64]
need = []
for k in range(129):
    lo,hi = 0,1<<25
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**3 <= (k**4 << 41): lo=mid
        else: hi=mid
    need.append(lo)
need=np.array(need)
Aub=np.c_[np.r_[-X.T,X.T],-np.ones(14)]
objtail=[256.]
den=1<<20
cache=defaultdict(lambda:deque(maxlen=5))
recent=deque(maxlen=20)
stats=Counter()
last_open=None

def solve_group(H,D,mask,m):
    global last_open
    idx=np.array([i for i in range(64) if mask>>i&1],dtype=int)
    E=Eall[idx]
    Aeq=np.c_[E,np.zeros(len(idx))]
    L=H@X.T
    states=np.zeros(len(H),dtype=np.int8)  # 0 needs LP; 1 excluded; 2 refine unless BB closes
    bestR=L*den
    bestB=np.abs(bestR).sum(1)-64*D*den

    def apply(c):
        supp,shift,mu=c
        if supp & ~mask: return
        rows=np.flatnonzero(states!=1)
        if not len(rows): return
        # All quantities in certificate checking are integers.
        cost=int(np.maximum(mu,0)@m + np.minimum(mu,0)@(64-m))
        R=L[rows]*den+D*shift
        B=np.abs(R).sum(1)-D*(cost+64*den)
        improve=B<bestB[rows]
        rr=rows[improve]
        bestB[rr]=B[improve]
        bestR[rr]=R[improve]
        closed=rows[B<=0]
        states[closed]=1
        stats["dual margin"]+=len(closed)

    seen=set()
    for c in itertools.chain(reversed(cache.get(mask,())),reversed(recent)):
        if id(c) not in seen:
            apply(c)
            seen.add(id(c))
        if (states==1).all(): break

    while (states==0).any():
        if time.monotonic()-start>limit: raise TimeoutError
        live=np.flatnonzero(states==0)
        t=live[np.argmax(H[live].sum(1))]
        res=linprog(np.r_[-L[t]/D,objtail],A_ub=Aub,b_ub=np.r_[-m,64-m],
                    A_eq=Aeq,b_eq=np.zeros(len(E)),bounds=[(-1,1)]*64+[(0,None)],method="highs")
        assert res.success
        stats['LP proposals']+=1
        p=np.rint(den*res.eqlin.marginals).astype(np.int64)
        mu=np.rint(den*(res.ineqlin.marginals[7:]-res.ineqlin.marginals[:7])).astype(np.int64)
        assert np.abs(p).max(initial=0)<2**33 and np.abs(mu).max()<2**33
        shift=p@E+X@mu
        supp=sum(1<<int(i) for i in idx[p!=0])
        c=(supp,shift,mu)
        apply(c)
        cache[mask].append(c)
        recent.append(c)
        # A floating primal is only a scheduling hint: NEVER use it to exclude.
        live=np.flatnonzero(states==0)
        if len(live):
            states[live[L[live]@res.x[:64]>64*D+1e-7]]=2
        if states[t]==0: states[t]=2

    jj=np.flatnonzero(states==2)
    if len(jj):
        R=bestR[jj]
        # Extend sign(R) oddly, including on zeros: twice each half-cube margin.
        a=np.repeat(np.sort(np.abs(R),axis=1),2,axis=1)
        k=(np.cumsum(a,axis=1)<bestB[jj,None]).sum(1)
        w=2*(np.where(R>=0,1,-1)@E.T)
        v=w*w
        easy=(v.max(1,initial=0)>4*k*k)|(v.sum(1)>512*k)
        states[jj[easy]]=1
        stats["shifted single/Parseval"]+=int(easy.sum())
        upper=np.sort(v,axis=1)[:,::-1]@cap[:len(idx)]
        for t in np.flatnonzero((~easy)&(upper>need[k])):
            full=np.zeros(128,dtype=np.int64)
            full[odd[idx]]=v[t]
            if (Kern@full[ix]).max()>need[k[t]]:
                states[jj[t]]=1
                stats["shifted BB"]+=1
    out=H[states!=1]
    if len(out): last_open=(D,out[0].tolist())
    return out

def process(H,D):
    # All endpoints are dyadic. Only current cell LOWER endpoints determine
    # unconditional forbidden masks; the objective uses its UPPER endpoints.
    raw=np.abs(H@X.T).sum(1)<=64*D
    stats["raw"]+=int(raw.sum())
    H=H[~raw]
    if not len(H): return H
    sq=(H-1)**2
    partial=np.c_[np.zeros(len(H),dtype=int),np.cumsum(sq,axis=1)]
    d=np.zeros_like(H)
    for k in range(1,8):
        d[:,:k]+=(partial[:,k,None]<=D*D)
        d[:,k:]+=(partial[:,k-1,None]+sq[:,k:]<=D*D)
    cubic=d.max(1)<=3
    isolated=d.min(1)<=1
    stats["cubic (prior)"]+=int(cubic.sum())
    stats["isolated"]+=int((~cubic&isolated).sum())
    keep=~(cubic|isolated)
    H,sq,d=H[keep],sq[keep],d[keep]
    if not len(H): return H
    m=2**(7-d)
    # Any k singleton sum is at most E|x_1+...+x_k|; m is sorted.
    bad=np.any(np.cumsum(m[:,::-1],axis=1)>np.abs(np.cumsum(X,axis=1)).sum(0),axis=1)
    stats["granularity impossible"]+=int(bad.sum())
    H,sq,m=H[~bad],sq[~bad],m[~bad]
    if not len(H): return H
    F=sq@bits[odd].T>D*D
    key=np.c_[np.packbits(F,axis=1,bitorder="little"),m.astype(np.uint8)]
    kk=np.ascontiguousarray(key).view('V15').ravel()
    order=np.argsort(kk)
    cuts=np.r_[0,np.flatnonzero(kk[order][1:]!=kk[order][:-1])+1,len(kk)]
    outs=[]
    for a,b in zip(cuts[:-1],cuts[1:]):
        if time.monotonic()-start>limit: raise TimeoutError
        rr=order[a:b]
        mask=int.from_bytes(key[rr[0],:8].tobytes(),'little')
        out=solve_group(H[rr],D,mask,m[rr[0]])
        if len(out): outs.append(out)
    return np.concatenate(outs) if outs else H[:0]

D=4
roots=np.array(list(itertools.combinations_with_replacement(range(1,5),7)))
parents=None
while D<=1024:
    todo=[]
    total=0
    before=stats.copy()
    try:
        for i in range(0,len(parents) if parents is not None else len(roots),64):
            if parents is None:
                H=roots[i:i+64]
            else:
                H=(2*parents[i:i+64,None,:]-bits).reshape(-1,7)
                H=H[np.all(H[:,1:]>=H[:,:-1],axis=1)]
            total+=len(H)
            out=process(H,D)
            if len(out): todo.append(out)
    except TimeoutError:
        print("time limit in denominator",D,"at parent offset",i,
              "of",len(parents) if parents is not None else len(roots),
              "last complete level remains valid; example retained:",last_open)
        break
    parents=np.concatenate(todo) if todo else np.empty((0,7),dtype=int)
    change=stats-before
    assert sum(change.values())-change["LP proposals"]+len(parents)==total
    print("denominator",D,"boxes",total,"unclosed",len(parents),dict(change),
          "seconds",round(time.monotonic()-start,1),flush=True)
    if not len(parents):
        print("ENTIRE SORTED CONTINUUM EXCLUDED conditional on the prior cubic and lower-arity exclusions")
        break
    print("example remaining upper numerator",parents[0].tolist(),flush=True)
    D*=2
```
