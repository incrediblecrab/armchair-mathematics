```python
from pathlib import Path
import sys, time, itertools
work = Path("/tmp/lr_peel_xe20lyyn")
sys.path.insert(0, str(work))

topcode = r'''
import itertools, time
from collections import Counter
import numpy as np
from bottom import signatures
from engine import lr, times, add, fromg

def inc(a, inds):
    a=list(a)
    for i in inds: a[i]+=1
    return tuple(a)

def top(beta, deadline):
    S=signatures(beta)
    weights=sorted({inc(u,(i,)) for u in S for i in range(7)})
    stats=Counter()
    examples={}
    for w in weights:
        if time.monotonic()>deadline:
            print("PARTIAL TOP",beta,dict(stats),flush=True)
            return False
        # d[k]=alpha[k]-alpha[k+1]. At d[k]>=w[k+1] the
        # lower skew row is detached, including at every stretch.
        dims=tuple(x+1 for x in w[1:])
        valid=np.ones(dims,dtype=bool)
        for k in range(6):
            if w[k+1]>w[k]:
                ix=[slice(None)]*6; ix[k]=slice(0,w[k+1]-w[k])
                valid[tuple(ix)]=False
        allbase=np.zeros(dims,dtype=np.int64)
        first=None
        for i in range(7):
            if not w[i]: continue
            u=list(w);u[i]-=1
            sig=S.get(tuple(u))
            if not sig: continue
            t=np.zeros(dims,dtype=np.int64)
            for need,mult in sig.items():
                # need[k] <= d[k]+[k=i]-[k+1=i].
                ix=tuple(max(0,x-(k==i)+(k+1==i)) for k,x in enumerate(need))
                t[ix]+=mult
            for k in range(6): np.cumsum(t,axis=k,out=t)
            allbase+=t
            if i==0: first=t

        for d0 in (0,1): # d0=1 represents every positive L-alpha[0]
            cnt=allbase if d0 or first is None else allbase-first
            ok=valid & (cnt==3)
            stats["base3_clipped"]+=int(ok.sum())
            if not ok.any(): continue
            # Every base term is monotone in the gaps. A base-three point
            # can climb to a maximal one without changing any parent count.
            mx=ok.copy()
            for k in range(6):
                lo=[slice(None)]*6;hi=lo.copy()
                lo[k]=slice(None,-1);hi[k]=slice(1,None)
                mx[tuple(lo)] &= ~ok[tuple(hi)]
            for idx in np.argwhere(mx):
                d=tuple(map(int,idx)); a=fromg(d); g=add(a,w)
                eligible=[i for i in range(7) if w[i] and ((d0,)+d)[i]]
                base={i:lr(inc(a,(i,)),beta,g) for i in eligible}
                assert sum(base.values())==3, (a,beta,g,d0,base)
                pos=tuple(i for i,v in base.items() if v)
                kind=tuple(sorted((base[i] for i in pos),reverse=True))
                a2,b2,g2=(times(2,t) for t in (a,beta,g))
                dbl={(i,j):lr(inc(a2,(i,j)),b2,g2)
                     for i,j in itertools.combinations_with_replacement(eligible,2)}
                total=sum(dbl.values())
                z=[v for (i,j),v in dbl.items() if not base[i] or not base[j]]
                stats["maxima"]+=1
                stats["eligible_"+str(len(eligible))]+=1
                stats["zero_parent_doubled_terms"]+=len(z)
                stats["positive_zero_parent_terms"]+=sum(v>0 for v in z)
                stats[str((kind,total))]+=1
                G=None
                if kind==(1,1,1):
                    G=lr(inc(times(3,a),pos),times(3,beta),times(3,g))
                    stats["balanced_"+str(G)]+=1
                exc=total not in (5,6) or (G is not None and G!=1) or any(z)
                if kind not in examples or exc:
                    L=a[0]+d0; U=beta[0]+2
                    A=(L,)+a; B=(U,)+beta; V=(L+U-1,)+g
                    direct=tuple(lr(times(m,A),times(m,B),times(m,V)) for m in (1,2,3))
                    assert direct[:2]==(3,total)
                    examples[kind]=(A,B,V,base,dbl,G,direct)
                    if exc:
                        print("TOP EXCEPTION",examples[kind],flush=True)
                        return False
        stats["weights_done"]+=1
    print("COMPLETE TOP",beta,dict(stats),flush=True)
    for k,v in sorted(examples.items()):
        print(" witness",k,v,flush=True)
    return True
'''
(work/"top.py").write_text(topcode)
from top import top
end=time.monotonic()+240
# Start with genuine seven-coordinate products, including three distinct
# repeated blocks; sweep other small shapes in order of increasing size.
front=[(3,2,2,1,1,0,0),(3,3,2,2,1,1,0),(3,2,1,1,1,0,0)]
shapes=[tuple(reversed(t))+(0,) for t in itertools.combinations_with_replacement(range(4),6)]
shapes=sorted((b for b in shapes if b[0] and sum((b.count(x)*(b.count(x)-1))//2 for x in set(b))<=9),
              key=lambda b:(sum(b),b))
for b in dict.fromkeys(front+shapes):
    if not top(b,end): break
```
