```python
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np

def add(x,y):
    return 3*((x//3+y//3)%3)+(x+y)%3

def subsets(t):
    L=[(0,0)]
    for x in t:
        L += [(d+1,add(s,x)) for d,s in L]
    return L

T=list(combinations_with_replacement(range(9),4))
O=list(combinations_with_replacement(range(9),5))
outer=np.array([sum(1<<i for i in {9*d+3*(s//3)+(-s%3)
                                    for d,s in subsets(o)}) for o in O],np.uint64)
B=np.zeros((len(T),5),np.uint16)
for i,t in enumerate(T):
    for d,s in subsets(t):
        B[i,d]|=1<<s
shift=np.zeros((9,512),np.uint16)
plus=np.zeros((512,512),np.uint16)
for h in range(1,512):
    bit=h&-h
    s=bit.bit_length()-1
    for v in range(9):
        shift[v,h]=int(shift[v,h^bit])|(1<<add(v,s))
for h in range(1,512):
    bit=h&-h
    plus[h]=plus[h^bit]|shift[bit.bit_length()-1]
lines=[1|(1<<s)|(1<<add(s,s)) for s in (1,3,4,5)]
ebits=np.array([[1<<(3*(-a%3)+b) for b in range(3)] for a in range(3)])
stats=Counter()
residual=Counter()
worst=None
for lo in range(0,len(T),8):
    Q=B[lo:lo+8]
    H=np.zeros((len(Q),len(T),13),np.uint16)
    for i in range(5):
        for j in range(5):
            H[:,:,2*i+j]|=plus[Q[:,i,None],B[None,:,j]]
    H=H.reshape(-1,13)
    # A line in the exact degree-6 layer gives a line of possible
    # (start,end) states for every number of blocks, even for an axis.
    # A triple of outer terms hits that line by EGZ in its C3 quotient.
    hasline=np.logical_or.reduce([(H[:,6]&l)==l for l in lines])
    stats["degree_6_line"]+=int(hasline.sum())
    ids=np.flatnonzero(~hasline)
    H=H[ids]
    A=np.zeros((len(H),3,3),np.uint32)
    R=A.copy()
    for d in range(13):
        e=((H[:,d,None,None]&ebits)!=0).astype(np.uint32)
        A|=e<<d
        R|=e<<(18-d)
    via=[]
    for k in range(3):
        F,G=A[:,:,k:k+1],A[:,k:k+1,:]
        V=np.zeros_like(A)
        for d in range(13):
            V|=((F>>d)&1)*(G<<d)
        via.append(V)
    D=via[0]|via[1]|via[2]
    pump=((D&R.transpose(0,2,1))!=0).any(axis=2)
    easy=pump[:,0]&(((D[:,0,0]>>15)&1)!=0)
    stats["empty_outer_pump_at_0"]+=int(easy.sum())
    Z=D*(pump[:,:,None]|pump[:,None,:])
    for k in range(3):
        Z|=via[k]*pump[:,k,None,None]
    for j in np.flatnonzero(~easy):
        key=sum(int((Z[j,a,b]>>(15-u))&1)<<(9*u+3*a+b)
                for u in range(6) for a in range(3) for b in range(3))
        if key&1:
            stats["empty_outer_pump_elsewhere"]+=1
        else:
            stats["inspect_outer"]+=1
            residual[key]+=1
            if worst is None:
                t=lo+int(ids[j])//len(T); v=int(ids[j])%len(T)
                worst=(T[t],T[v],key)

bad=0
for key,cnt in residual.items():
    bad+=cnt*int(np.count_nonzero((outer&np.uint64(key))==0))
print("exclusive block counts",dict(stats))
print("remaining endpoint signatures",len(residual),"uncovered block/outer pairs",bad)
print("total block/outer pairs",len(T)**2*len(O),"counted blocks",sum(stats.values()))
if worst:
    print("first requiring outer checks",worst[:2])

# Independently verify the degree-6 line certificate, with indexed
# counts, for the exceptional template from the first experiment.
E=np.zeros((3,3),dtype=object)
for i,s in subsets((0,0,0,0)):
    for j,t in subsets((4,4,8,8)):
        if 2*i+j==6:
            v=add(s,t); E[-(v//3)%3,v%3]+=1
print("exceptional restricted M_6",E.tolist())
for m in (2,5):
    P=np.linalg.matrix_power(E,m)
    counts=[sum(P[s//3,-(s%3)%3] for d,s in subsets(o) if d==3) for o in O]
    print("exceptional m",m,"min indexed count using 6 per block and 3 outer",min(counts))
# For any line, check the outer triple assertion directly as well.
print("outer multisets missing a triple on each line",
      [sum(not any(d==3 and (l>>s)&1 for d,s in subsets(o)) for o in O) for l in lines])
```
