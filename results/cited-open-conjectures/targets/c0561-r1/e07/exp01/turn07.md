```python
# Local circular certificate for arbitrary labeled pinned families when each
# missing trace through rank four can be chosen empty or full. Test the
# inequality locally, rather than assuming that a missing four-set is rare.
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np

def arc(i,k):
    return sum(1<<((i+j)%9) for j in range(k))
arcs=[arc(i,k) for k in range(1,9) for i in range(9)]
inc=[sum(1<<j for j,b in enumerate(arcs) if a&b not in (a,b)) for a in arcs]
idx={a:i for i,a in enumerate(arcs)}
wt=[comb(9,a.bit_count()) for a in arcs]
families=[]; scores=[]
def visit(rem,f,S):
    families.append(f);scores.append(S)
    while rem:
        bit=rem&-rem; rem-=bit;j=bit.bit_length()-1
        visit(rem&inc[j],f|bit,S+wt[j])
visit((1<<72)-1,0,0)
S=np.array(scores,np.int32)
lo=np.array([f%(1<<64) for f in families],np.uint64)
hi=np.array([f>>64 for f in families],np.uint64)
def hits(mask):
    return ((lo & np.uint64(mask%(1<<64)))!=0)|((hi & np.uint64(mask>>64))!=0)
def cell(x,t):
    return sum(1<<j for j,a in enumerate(arcs) if a&x==t)
def members(i):
    return [a for j,a in enumerate(arcs) if families[i]>>j&1]
# Scale by 9 rather than 252: the expected charge for a fixed missing
# s-set is C(9,s)*w_s / 252 per occurrence as an arc.
deficits=1134-S
U=np.zeros(len(S),np.int32)
miss=np.zeros((5,len(S)),np.int32)
ownmiss=np.zeros(len(S),np.int32)
for s in range(1,5):
    for i in range(9):
        x=arc(i,s)
        bad=~(hits(cell(x,x)) & hits(cell(x,0)))
        miss[s]+=bad
        if s==4:
            owned=hits((1<<idx[x])|(1<<idx[511^x]))
            U+=~owned
            ownmiss+=owned&bad
# U here is unowned by an actual central mask or its complement, independent
# of shattering. On a shattered set this is exactly the definition of b.
cost=deficits-21*U-(8*miss[1]+27*miss[2]+48*miss[3]+21*miss[4]+21*ownmiss)
# Local cyclic restriction may be empty even if global H is nonempty;
# h_0=1 is guaranteed by pins and is never charged here.
print("local cost histogram near minimum",sorted(Counter(map(int,cost)).items())[:12])
print("minimum by largest selected arc weight")
wm=np.zeros(len(S),np.int32)
for j,w in enumerate(wt): wm=np.where(hits(1<<j),np.maximum(wm,w),wm)
for w in sorted(set(wm)):
    z=np.flatnonzero(wm==w); i=z[cost[z].argmin()]
    print(w,int(cost[i]),"S",int(S[i]),"U",int(U[i]),"miss",miss[1:,i].tolist(),
          "owned missing",int(ownmiss[i]),"witness",members(i))
# Exact average over placements of both pins, allowing all cyclic restrictions
# compatible with them. Use bitset intersections to extract each minimum.
order=np.argsort(cost,kind="stable")
def packed(v):
    return int.from_bytes(np.packbits(v[order],bitorder="little").tobytes(),"little")
eligible=[]
for p in range(512):
    ban=sum(1<<j for j,a in enumerate(arcs) if a!=p and (a&p) in (a,p))
    ok=~hits(ban)
    if p in idx:ok &= hits(1<<idx[p])
    eligible.append(packed(ok))
ordered=cost[order]
ranks=[[v for v in range(512) if v.bit_count()==k] for k in range(10)]
ans={}
for i in range(1,5):
    orb=Counter(min(((a<<s)|(a>>(9-s)))&511 for s in range(9)) for a in ranks[4+i])
    for j in range(1,5):
        for c in range(max(0,i+j-5),min(i,j-1)+1):
            cnt=total=0
            for a,mul in orb.items():
                for b in ranks[j]:
                    if (a&b).bit_count()!=c:continue
                    p=eligible[a]&eligible[b]
                    assert p
                    total+=mul*int(ordered[(p&-p).bit_length()-1]);cnt+=mul
            assert cnt==comb(9,4+i)*comb(4+i,c)*comb(5-i,j-c)
            ans[i,j,c]=Fraction(28*total,cnt)
print("bounds with extreme missing traces:",[(k,str(z)) for k,z in ans.items()])
print("certified branches under this condition",sum(z>=0 for z in ans.values()),"/",len(ans))
```
