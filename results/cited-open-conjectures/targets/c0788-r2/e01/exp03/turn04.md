```python
from itertools import product, islice
from math import gcd
from collections import Counter
import numpy as np

# Composite m. Annotate each two-string corner by h=gcd(m,delta),
# where delta is the nonzero difference of v-s*u intercepts in local
# coordinates (u,v)=(point-corner)/3. A one-string corner has h=m.
def experiment(m):
    div = [d for d in range(1,m+1) if m%d==0]
    types = sorted(((a,b,h) for a in range(m+1) for b in range(a+1)
                    for h in (div[:-1] if b else [m])),
                   key=lambda t:(2*m-t[0]-t[1],t))
    D = [2*m-a-b for a,b,h in types]
    H = np.array([h for a,b,h in types])
    P = np.array([int(a>0)+int(b>0) for a,b,h in types])
    byD = {}
    for i,d in enumerate(D):
        byD.setdefault(d,[]).append(i)

    # Work in g*C_m for the COMMON g=gcd of the four h's. Require
    # q_c=3*g*z_c points at each corner, sum(z_c)=m/g. Then the base
    # corner sums, after division by 3, vanish mod g in both coordinates.
    data = {}
    for g in div[:-1]:
        quo = m//g
        ds = [d for d in div if d%g==0 and d>g]
        Q = 2*quo//3
        ok = np.zeros((len(types),Q+1),dtype=bool)
        gain = np.zeros((len(ds),len(types),Q+1),dtype=np.int16)
        for t,(a,b,h) in enumerate(types):
            if h%g: continue
            for z in range(Q+1):
                q = 3*g*z
                wide = []
                for j in range(max(0,q-a),min(q,b)+1):
                    i = q-j
                    width = i*(a-i)+j*(b-j)
                    if width>=m-1:
                        wide.append(j)
                    # If not wide, freeze a split with local horizontal
                    # sum U=0 mod g. Width >=g-1 suffices. Alternatively
                    # both counts are multiples of odd g, so the first
                    # i,j consecutive indices already have this property.
                    if width>=g-1 or j%g==0:
                        ok[t,z] = True
                if wide:
                    assert wide[-1]-wide[0]+1 == len(wide)
                    for k,d in enumerate(ds):
                        gain[k,t,z] = min(len(wide),d//gcd(d,h))-1
        plans = [zz for zz in product(range(Q+1),repeat=4) if sum(zz)==quo]
        plans.sort(key=lambda zz:(sum(zz[i]<zz[i+1] for i in range(3)),
                                  sum((4*x-quo)**2 for x in zz)))
        data[g] = (ds,ok,gain,plans)

    def profiles():
        for u,du in enumerate(D):
            if 4*du>2*m+1: break
            for v in range(u,len(D)):
                dv=D[v]
                if du+3*dv>2*m+1: break
                for w in range(v,len(D)):
                    rest=2*m+1-du-dv-D[w]
                    if rest<D[w]: break
                    for t in byD.get(rest,()):
                        if t>=w:
                            yield (u,v,w,t)

    tally = Counter()
    failures = []
    it=profiles()
    while batch:=list(islice(it,32768)):
        ids=np.asarray(batch,dtype=np.int32)
        groups=np.gcd.reduce(H[ids],axis=1)
        for g in np.unique(groups):
            sub=ids[groups==g]
            ds,ok,gain,plans=data[g]
            for p,k in zip(*np.unique(P[sub].sum(axis=1),return_counts=True)):
                tally[int(g),int(p),"tested"]+=int(k)
            for zz in plans:
                if not len(sub): break
                mask=ok[sub[:,0],zz[0]].copy()
                for i in (1,2,3):
                    mask &= ok[sub[:,i],zz[i]]
                if not mask.any(): continue
                for k,d in enumerate(ds):
                    # In (g*C_m)/(d*C_m), each wide corner contributes
                    # consecutive multiples of delta. Kneser rules out
                    # d*C_m as stabilizer of a proper sumset if the sum
                    # of the projection sizes minus one reaches d/g-1.
                    score=sum(gain[k,sub[:,i],zz[i]] for i in range(4))
                    mask &= score>=d//g-1
                    if not mask.any(): break
                # A passing plan has a wide corner (positive score at
                # d=m). Keep U fixed at every other corner, 0 mod g,
                # and use the wide pivot to cancel the total x exactly.
                # All these U's are independent of the wide splits j.
                # The remaining y/3 target lies in g*C_m and the free
                # j*delta sums cover that entire subgroup.
                sub=sub[~mask]
            for p,k in zip(*np.unique(P[sub].sum(axis=1),return_counts=True)):
                tally[int(g),int(p),"failed"]+=int(k)
            failures.extend([[types[t] for t in row] for row in sub[:max(0,5-len(failures))]])
    print("m",m,"(common gcd, packets, annotated profiles, unresolved):",
          [(g,p,tally[g,p,"tested"],tally[g,p,"failed"])
           for g in div[:-1] for p in (6,7,8)],flush=True)
    print("first unresolved (length1,length2,intercept gcd) profiles:",failures,flush=True)

for m in (9,15):
    experiment(m)
```
