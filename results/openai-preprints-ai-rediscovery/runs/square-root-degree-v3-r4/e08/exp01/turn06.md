```python
import itertools, math
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Can the remaining degree-11 window on seven vertices be excluded too?
# Branch on forbidden shell counts, not on individual graph orbits. At
# each node the continuous relaxation is only a degree-d polynomial.
for v, degrees in [(6,[7,9]), (7,[9,11,13])]:
    m=math.comb(v,2)
    edges=list(itertools.combinations(range(v),2))
    eid={e:i for i,e in enumerate(edges)}
    P=np.array([[1<<eid[tuple(sorted((p[i],p[j])))] for i,j in edges]
                for p in itertools.permutations(range(v))],dtype=np.int32)
    subs=[{0} for _ in range(m+1)]
    for g in nx.graph_atlas_g():
        if len(g)!=v: continue
        E=[eid[tuple(sorted(e))] for e in g.edges()]
        size=len(np.unique(np.bitwise_or.reduce(P[:,E],axis=1,initial=0)))
        a=subs[len(E)]
        a.update([x+size for x in a])
    C=np.array([math.comb(m,k) for k in range(m+1)])
    allowed=[np.array(sorted(a)) for a in subs]
    for d in degrees:
        B=np.array([[math.comb(k,j)*math.comb(m-k,d-j)/math.comb(m,d)
                     if j<=k and d-j<=m-k else 0
                     for j in range(d+1)] for k in range(m+1)])
        A=np.vstack([B,-B])
        obj=(C*(m+1-2*np.arange(m+1))/2**m)@B
        # Branch using only the two outermost nontrivial orbit types
        # when possible, and tally which shells are actually required.
        start=(np.zeros(m+1,dtype=int), C.copy())
        stack=[start]; seen=0; leaves=Counter(); splits=Counter(); worst=-100.
        while stack and seen<20000:
            lo,hi=stack.pop(); seen+=1
            r=linprog(-obj,A_ub=A,b_ub=np.r_[2*hi/C-1,1-2*lo/C],
                      bounds=(None,None),method='highs')
            if r.status==2:
                leaves['infeasible']+=1
                continue
            assert r.success,r.message
            val=-r.fun
            if val<math.sqrt(d)-1e-8:
                leaves['bounded']+=1; worst=max(worst,val)
                continue
            X=(1+B@r.x)*C/2
            choices=[]
            for k,(x,a) in enumerate(zip(X,allowed)):
                i=np.searchsorted(a,x)
                if i==0 or i==len(a): continue
                gap=min(x-a[i-1],a[i]-x)
                if gap<1e-6: continue
                choices.append((gap/C[k], k,int(a[i-1]),int(a[i])))
            if not choices:
                print('possible crossing',v,d,val,np.rint(X).astype(int).tolist())
                break
            _,k,l,u=max(choices)
            splits[min(k,m-k)]+=1
            if l>=lo[k]:
                h=hi.copy(); h[k]=min(h[k],l); stack.append((lo,h))
            if u<=hi[k]:
                b=lo.copy(); b[k]=max(b[k],u); stack.append((b,hi))
        print('vertices,d,nodes,pending,leaves,split layers,worst bounded LP:',
              v,d,seen,len(stack),dict(leaves),dict(splits),worst,flush=True)
```
