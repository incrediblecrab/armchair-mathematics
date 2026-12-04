```python
from math import comb
from collections import Counter, deque
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def screen(n):
    kmax = n//2
    ks = range(kmax+1)
    sizes = np.array([C(n,k) for k in ks], dtype=np.int64)
    F = np.array([[C(n-8,k-i) for k in ks] for i in range(9)])
    D = F[:4] - F[8:4:-1]
    # Number of minus outputs on layer k, starting from majority-seven.
    base = np.array([sum(C(7,j)*C(n-7,k-j) for j in range(4,8)) for k in ks])
    states = {}
    moves = [np.eye(4,dtype=int)[j]*sg for j in range(4) for sg in (-1,1)]
    def enum(h,row,j):
        if j==3:
            lb,ub = -int(row[j]),int(sizes[j]-row[j])
            for v,d,m in zip(row,D[j],sizes):
                v,d,m = int(v),int(d),int(m)
                if d>0: lb,ub=max(lb,-(v//d)),min(ub,(m-v)//d)
                if d<0: lb,ub=max(lb,-((m-v)//(-d))),min(ub,v//(-d))
                if d==0 and not 0<=v<=m: return
            for z in range(lb,ub+1):
                H=(*h,z)
                r=row+z*D[j]
                # A directed edge needs room for the ENTIRE incoming + face and
                # minus opposite face on every shell, not just a feasible result.
                ok=((sizes-r >= F) & (r >= F[::-1])).all(axis=1)
                mask=sum((1<<i) for i in range(9) if ok[i])
                states[H]=(140-sum(a*(8-2*i) for i,a in enumerate(H)),mask)
            return
        for z in range(-int(row[j]),int(sizes[j]-row[j])+1):
            enum((*h,z),row+z*D[j],j+1)
    enum((),base,0)
    root=(0,)*4
    dictrow=np.array([C(n-1,k-1) for k in ks])
    z=dictrow-base
    dr=[]
    for j in range(4):
        dr.append(int(z[j]))
        z=z-dr[-1]*D[j]
    assert not z.any()
    dr=tuple(dr)
    assert states[dr][0]==64
    def bfs(origin,floor,allow):
        reach={origin:None}
        todo=deque([origin])
        while todo:
            u=todo.popleft()
            mask=states[u][1]
            for i in allow:
                if i==4 or not mask>>i & 1: continue
                j=min(i,8-i)
                v=list(u); v[j]+=1 if i<4 else -1
                v=tuple(v)
                assert v in states and states[v][1]>>(8-i)&1
                if states[v][0]>=floor and v not in reach:
                    reach[v]=(u,i)
                    todo.append(v)
        return reach
    print('n',n,'#profiles',len(states),'unrestricted shell maximum',max(x[0] for x in states.values()))
    for seed,origin in [('maj',root),('dict',dr)]:
        reach=bfs(origin,-10000,range(9))
        opt=max(states[u][0] for u in reach)
        print(seed,'reachable',len(reach),'max',opt,'best shell profiles:',
              [(u,tuple(base+np.array(u)@D)) for u in reach if states[u][0]==opt][:4])
        targets=[142,150,160,170] if seed=='maj' else [142,170]
        for target in targets:
            if target>opt: continue
            floor=states[origin][0]
            while True:
                rr=bfs(origin,floor,range(9))
                end=next((u for u in rr if states[u][0]>=target),None)
                if end is not None: break
                floor-=2
            path=[]
            while end!=origin:
                end,i=rr[end]
                path.append(i)
            print('target',target,'best bottleneck',floor,'shortest relaxed path at bottleneck:',path[::-1])
    rr=bfs(root,-10000,range(2,9))
    print('maj forbidding + faces of weights 0,1:',len(rr),'max',max(states[u][0] for u in rr),flush=True)

for n in (16,17,18):
    screen(n)
```
