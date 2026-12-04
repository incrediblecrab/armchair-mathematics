```python
import numpy as np
from collections import Counter

def four_tables():
    masks=np.arange(65536,dtype=np.int32)
    pts=np.arange(16)
    bits=(masks[:,None]>>pts)&1
    W=(1-2*bits).astype(np.int16)
    for d in (1,2,4,8):
        t=W.reshape(-1,16//(2*d),2*d)
        u,v=t[:,:,:d].copy(),t[:,:,d:].copy()
        t[:,:,:d],t[:,:,d:]=u+v,u-v
    perms=[pts^(1<<i) for i in range(4)]
    for i in range(3):
        z=((pts>>i)^(pts>>(i+1)))&1
        perms.append(pts^(z*(3<<i)))
    trans=[(bits[:,p]@(1<<pts)).astype(np.int32) for p in perms]+[65535-masks]
    seen=np.zeros(65536,dtype=bool)
    reps=[]
    for i in range(65536):
        if seen[i]: continue
        orb=[i]; seen[i]=True
        for j in orb:
            for tr in trans:
                k=tr[j]
                if not seen[k]:
                    seen[k]=True
                    orb.append(k)
        reps.append((i,len(orb)))
    return W,reps

# The odd extension F(t,x)=t f(tx) has these 32 possible supported sets.
W,reps=four_tables()
print('four-bit first-cofactor orbits',len(reps),flush=True)
os=np.array([s+(32 if s.bit_count()%2==0 else 0) for s in range(32)])
inc=((os[:,None]>>np.arange(6))&1).astype(np.int32)
sing=[1,2,4,8,16,0]
quint=[(63^(1<<i))&31 for i in range(6)]
hist=Counter()
hard=Counter()
example={}
def count(tag,k):
    hist[tag]+=int(k)*mult

for rep,mult in reps:
    w=np.concatenate((W[rep]+W,W[rep]-W),axis=1)
    a=np.abs(w[:,sing]).astype(np.int32)
    a2=a*a
    slack=1024-a2.sum(axis=1)
    l1=a.sum(axis=1)<=32
    count('L1<=1',l1.sum())
    # Uniform on k supported quintuples with the smallest omitted singleton squares.
    miss=np.sort(np.where(w[:,quint]!=0,a2,100000),axis=1)
    qok=np.any(miss.cumsum(axis=1)<=slack[:,None]*np.arange(6),axis=1)
    count('quint distribution',np.sum(~l1&qok))
    J=np.flatnonzero(~l1&~qok)
    if not len(J): continue
    active=((a[J]!=0)@(1<<np.arange(6))).astype(np.int32)
    cov=np.any((w[J]!=0)&((active[:,None]&os)==active[:,None]),axis=1)
    count('other cover',cov.sum())
    J=J[~cov]
    if not len(J): continue
    # Uniform on all supported sets above each cardinality cutoff.
    for cutoff in (3,1):
        m=(w[J]!=0)&(inc.sum(axis=1)>=cutoff)
        k=m.sum(axis=1)[:,None]
        p=m.astype(np.int32)@inc
        # Round UP each summand in units 1/(1024*1024).
        val=(1024*a2[J]*k+np.maximum(1,p)-1)//np.maximum(1,p)
        ok=np.all((a[J]==0)|(p!=0),axis=1)&(val.sum(axis=1)<=1024**2)
        count('uniform cutoff '+str(cutoff),ok.sum())
        J=J[~ok]
        if not len(J): break
    if not len(J): continue
    # For two monomials covering all active indices, optimize their mixing
    # probability exactly: the excess over sum_i a_i^2 is 2 sqrt(A B).
    active=((a[J]!=0)@(1<<np.arange(6))).astype(np.int32)
    totals=a2[J]@(((np.arange(64)[:,None]>>np.arange(6))&1).T)
    ok=np.zeros(len(J),dtype=bool)
    for u in range(32):
        for v in range(u):
            x,y=int(os[u]),int(os[v])
            ok|=((w[J,u]!=0)&(w[J,v]!=0)&((active&(x|y))==active)
                &(4*totals[:,x&~y]*totals[:,y&~x]<=slack[J]**2))
    count('two monomials',ok.sum())
    for j in J[~ok]:
        m=int((a[j]!=0)@(1<<np.arange(6)))
        ss={int(s)&m for s in os[w[j]!=0]}
        M=tuple(sorted(s for s in ss if not any(s!=t and s&t==s for t in ss)))
        key=tuple(map(int,a[j])),M
        hard[key]+=mult
        example[key]=(rep,int(j))
print('exact counts out of 2^32:',hist,'unresolved',sum(hard.values()),'signatures',len(hard))
assert sum(hist.values())+sum(hard.values())==2**32
for key,num in hard.most_common(12):
    print(key,'count',num,'five-bit half mask',hex(example[key][0]|(example[key][1]<<16)))
```
