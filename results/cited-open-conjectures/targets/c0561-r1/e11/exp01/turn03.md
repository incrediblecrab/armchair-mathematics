```python
import numpy as np
from itertools import combinations
from math import comb, lcm
from scipy.optimize import linprog
from time import monotonic

# Exact upper certificates for entire allowed universes, not enumeration
# of their subfamilies. Use the replayed nine-point antichain inequality.
pw=[1]
for _ in range(15):
    a=2*pw[-1]; pw.append(a^(19 if a&16 else 0))
assert pw[-1]==1 and len(set(pw[:-1]))==15
lg={a:i for i,a in enumerate(pw[:-1])}
pm=np.array([[b if x==0 else b^pw[(lg[x]+e)%15] for x in range(16)]
             for b in range(16) for e in range(15)],dtype=np.int32)
tab=[]
for off in (0,8):
    z=np.zeros((256,240),dtype=np.uint16)
    for i in range(1,256):
        z[i]=z[i&(i-1)]|(1<<pm[:,off+(i&-i).bit_length()-1])
    tab.append(z)
oid=np.full(65536,-1,dtype=np.int32)
reps=[]; w=[]
for t in range(65536):
    if oid[t]<0:
        q=np.unique(tab[0][t&255]|tab[1][t>>8])
        oid[q]=len(w); reps.append(t); w.append(len(q))
w=np.array(w); ranks=np.array([s.bit_count() for s in reps])
seven=np.where(ranks==7)[0]
oid7=np.full(len(w),-1,dtype=np.int32); oid7[seven]=np.arange(len(seven))
def subs(s):
    v=[0]
    while s:
        b=s&-s; s-=b; v += [t|b for t in v]
    return np.array(v,dtype=np.int32)
def allowed(s,t):
    ok=np.ones(len(w),dtype=bool)
    ok[oid[t|subs(65535^s)]]=False
    return ok
def pin(s):
    ok=np.ones(len(w),dtype=bool)
    ok[oid[subs(s)]]=False; ok[oid[s|subs(65535^s)]]=False
    ok[oid[s]]=True
    return ok
# For block J of size 9 and X subset J, form P_X(A), exactly the
# outside settings at which the permitted universe realizes every
# trace on X. Every subfamily has its analogous pattern contained
# in this one. Outside downshifts preserve cardinality, are monotone,
# and only leave sets shattered by that pattern. Total rank >7 is
# therefore unusable. At total rank 7 charge to the actual face orbit.
den=lcm(*(comb(9,i) for i in range(5)))
coef=np.array([a*den//comb(9,i) for i,a in enumerate((1,8,27,48,42))])
idxX=np.array([i for i in range(512) if i.bit_count()<=4])
score=np.array([coef[i.bit_count()] for i in idxX],dtype=np.int64)
pop8=np.array([i.bit_count() for i in range(128)])
tot=np.array([i.bit_count() for i in idxX])[:,None]+pop8
lo=(tot<=6); top=(tot==7)
lo_price=lo*score[:,None]
top_price=np.broadcast_to(score[:,None],top.shape)[top]
def makeJ(j):
    a,b=subs(j),subs(65535^j)
    masks=a[:,None]|b
    return oid[masks],oid7[oid[masks[idxX][top]]]
blocks=[makeJ(s) for s in reps if s.bit_count()==9]
def patterns(z):
    # Recursively project the nine-point fiber; keep a coordinate
    # (both values required) only AFTER existential projection of all
    # discarded coordinates. Store compact rows for each retained X.
    out=np.ones((512,128),dtype=bool)
    def rec(arr,d,keep):
        if d==9:
            out[keep]=arr.all(axis=0)
            return
        n=arr.shape[0]//2
        rec(arr[:n]|arr[n:],d+1,keep)
        if keep.bit_count()<4:
            # Previously retained coordinates index the middle dimension.
            rec(np.concatenate((arr[:n],arr[n:]),axis=1),d+1,keep|(1<<(8-d)))
    # An alternative bottom-up projection DAG: drop coordinates in
    # increasing order; each mask has a unique predecessor. Each array
    # has rows enumerated by its surviving coordinate bits.
    def drop(arr,p,mask):
        q=mask
        if q.bit_count()<=4: out[q]=arr.all(axis=0)
        for i in range(p,9):
            b=1<<i
            i2=(q&(b-1)).bit_count()
            v=arr.reshape(-1,2,1<<i2,128)
            drop((v[:,0]|v[:,1]).reshape(-1,128),i+1,q^b)
    drop(z,0,511)
    return out[idxX]
def cert(ok,repeat=2):
    rows=[]; low=[]
    rng=np.random.default_rng(20261202)
    for block,orbs in blocks:
        pat=patterns(ok[block])
        for r in range(repeat):
            a=pat.copy()
            for b in rng.permutation(7).tolist():
                v=a.reshape(len(idxX),-1,2,1<<b)
                z=v[:,:,0,:].copy()
                v[:,:,0,:]|=v[:,:,1,:]; v[:,:,1,:]&=z
            low.append(int(lo_price[a].sum()))
            v=np.zeros(len(seven),dtype=np.int64)
            np.add.at(v,orbs,top_price*a[top])
            rows.append(v)
    # A missing seven-face in the allowed universe remains missing
    # in every candidate. Test from the definition before charging.
    can=np.array([all(ok[oid[t|subs(65535^reps[i])]].any()
                      for t in subs(reps[i])) for i in seven])
    c=np.array(low); A=np.array(rows)
    # Normalize each row by averaging its certificates over the group.
    # A fractional optimizer proposes a mixture; round and bound using
    # only integers, so numerical LP status is never the certificate.
    n=len(c); g=int(can.sum())
    obj=np.r_[10*c/den, np.ones(g)]
    mat=np.hstack((10*A[:,can].T/den,-np.eye(g)))
    sol=linprog(obj,A_ub=mat,b_ub=3*w[seven][can],
                A_eq=np.r_[np.ones(n),np.zeros(g)][None,:],b_eq=[1],
                bounds=(0,None),method='highs')
    assert sol.success
    mix=np.rint(100000*sol.x[:n]).astype(np.int64)
    D=int(mix.sum())*den
    ub=10*int(mix@c)-80080*D+int(np.maximum(
        0,10*(mix@A[:,can])-3*D*w[seven][can]).sum())
    return ub//D, int(w[seven][can].sum()), int((mix!=0).sum())
start=monotonic()
print('integer certificate units',den,'block representatives',len(blocks),flush=True)
cases=[
    ('unrestricted',np.ones(len(w),dtype=bool)),
    ('8-flat missing singleton',allowed(0xff,1)),
    ('8-flat missing pair',allowed(0xff,3)),
    ('8-generic missing singleton',allowed(0x17f,1)),
    ('7-generic missing singleton',allowed(0x7f,1)),
    ('7-small-orbit missing singleton',allowed(0x57c,4)),
    ('7-generic missing full trace',allowed(0x7f,0x7f)),
    ('flat singleton + generic 7 full',allowed(0xff,1)&allowed(0x7f,0x7f)),
    ('flat singleton + pinned 7-orbit',allowed(0xff,1)&pin(0x7f)),
    ('pinned 8-flat',pin(0xff)),
    ('all ranks 7 and 8',np.isin(ranks,[7,8])),
    ('ranks 7,8; flat singleton absent',np.isin(ranks,[7,8])&allowed(0xff,1)),
]
for name,ok in cases:
    ub,h,n=cert(ok)
    print(name,': allowed',sum(w[ok]),'shatterable 7',h,
          'integer Delta upper',ub,'mixture support',n,flush=True)
print('seconds',round(monotonic()-start,2))
```
