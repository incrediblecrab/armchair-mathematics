```python
from itertools import combinations
from collections import Counter
import numpy as np

# Complete the affine-span <=4 case. The four rank-three marks below,
# together with the fourteen rank-four marks already tested, exhaust
# possible first marks in that span. Do not prescribe the second mark.
A3=[[0,1,3,9,0,1,3,9,13],[0,1,3,9,0,1,3,10,12],
    [0,1,3,9,0,1,4,10,14],[0,1,3,9,4,10,14,17,23]]
pw=3**np.arange(4)
g=(np.arange(81)[:,None]//pw%3).astype(np.int16)
add=np.stack([((g+v)%3)@pw for v in g]).astype(np.int16)
neg=((-g%3)@pw).astype(np.int16)

def layers(S):
    D=np.zeros((19,81),np.int64); D[0,0]=1
    for v in S: D[1:]+=D[:-1][:,add[neg[v]]]
    return D

def bits(indices):
    return sum(1<<int(i) for i in indices)

def search(A,t,mode,budget=180000):
    D=layers(A)
    ok=np.ones((10,81),bool)
    # A missing 6-sum at t forbids both an i-sum of B and the
    # reflected (9-i)-sum, since sigma(B)=0.
    for i in range(7):
        ok[i] &= D[6-i,add[t,neg]]==0
        ok[9-i] &= D[6-i,add[t]]==0
    cap1=D[2,neg]==0
    cap2=D[1,neg[add]]==0
    X=[x for x in range(81) if cap1[x] and ok[1,x]
       and (mode!="span3" or x<27)]
    # For span four, put the outside sites first. Every admissible
    # B must use at least one, so only those first branches are needed.
    X.sort(key=lambda x:(x<27,x))
    copies=[x for x in X for _ in range(1+int(x not in A and
            cap2[x,x] and ok[2,add[x,x]]))]
    ix=np.array(copies,dtype=int); m=len(ix)
    pair=cap2[np.ix_(ix,ix)] & ok[2,add[np.ix_(ix,ix)]]
    nbr=[bits(np.flatnonzero(row)) for row in pair]
    masks=[bits(np.flatnonzero(ix==z)) for z in range(81)]
    nodes=0
    def dfs(P,B,s,F):
        nonlocal nodes
        nodes+=1
        if nodes>budget: return "budget"
        k=9-len(B)
        if k==1:
            z=int(neg[s])
            if P&masks[z] and F[1,z]:
                seq=B+[z]; E=layers(A+seq)
                assert E[3,0]==0 and E[6,t]==0 and layers(seq)[9,0]==1
                assert (max(seq)>=27)==(mode=="span4")
                return seq
            return None
        last=-1
        while P.bit_count()>=k:
            bit=P&-P; P^=bit; j=bit.bit_length()-1; z=copies[j]
            if mode=="span4" and not B and z<27: break
            if z==last or not F[1,z]: continue
            last=z; T=P&nbr[j]
            for b in B: T&=~masks[int(neg[add[z,b]])]
            if T.bit_count()<k-1: continue
            ans=dfs(T,B+[z],int(add[s,z]),F[:-1]&F[1:][:,add[z]])
            if ans is not None: return ans
        return None
    ans=dfs((1<<m)-1,[],0,ok)
    return ans,nodes

for mode in ("span3","span4"):
    counts=Counter(); out=[]
    for a,A in enumerate(A3):
        D=layers(A)
        # Every t outside the first flat is equivalent to e4 under a
        # shear and scaling fixing that flat pointwise.
        targets=np.flatnonzero(D[6,:27]==0).tolist()+([27] if mode=="span4" else [])
        nodes=0
        for t in targets:
            z,k=search(A,t,mode); nodes+=k
            if z is None: counts["impossible"]+=1
            elif z=="budget": counts["unfinished"]+=1; out.append((a,t,z))
            else:
                counts["realized missing six-layer"]+=1
                E=layers(A+z); q=27 if mode=="span3" else 81
                full=[h for h in range(3,18) if E[h-3,:q].all()]
                out.append((a,t,z,full))
        print(mode,"first mark",a,"target tests",len(targets),"DFS nodes",nodes,flush=True)
    print(mode,"exact classification",dict(counts),"exceptions",out,flush=True)
```
