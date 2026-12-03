```python
from functools import lru_cache
from collections import Counter
from time import monotonic
import sympy as sp

def lr(lam, mu, nu, limit=None):
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)):
        return 0
    cells = [(i,j) for i in range(len(nu)) for j in range(nu[i]-1,lam[i]-1,-1)]
    index = {x:t for t,x in enumerate(cells)}
    nb = [(index.get((i-1,j),-1),index.get((i,j+1),-1)) for i,j in cells]
    word, used = [0]*len(cells), [0]*len(mu)
    count = 0
    def visit(t):
        nonlocal count
        if t==len(word):
            count += 1
            return
        above,right = nb[t]
        low = 0 if above<0 else word[above]+1
        high = len(mu) if right<0 else word[right]+1
        for x in range(low,high):
            if used[x]==mu[x] or (x and used[x]>=used[x-1]):
                continue
            word[t]=x
            used[x]+=1
            visit(t+1)
            used[x]-=1
            if limit is not None and count>=limit:
                return
    visit(0)
    return count

def witnesses(n, size_bound=22, slack_bound=6, seconds=100):
    V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    I = [v for v in V if min(*v,n-sum(v))>0]
    D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    def step(v,t):
        x,y = D[t%6]
        return v[0]+x,v[1]+y
    edges, rh, A = {}, [], []
    for v in V:
        for t in range(3):
            w,a,b = step(v,t),step(v,t-1),step(v,t+1)
            if w in V and a in V and b in V:
                edges[frozenset((v,w))] = len(rh)
                rh.append((v,w,a,b))
                A.append(tuple(int(x==v)+int(x==w)-int(x==a)-int(x==b) for x in I))
    def edge(v,t):
        return edges[frozenset((v,step(v,t)))]
    pairs = [tuple((edge(v,t),edge(v,t+3)) for t in (0,2,4)) for v in I]
    k,m = len(I),len(A)
    cost = [0]*m
    for r in range(1,n):
        for v,ts in [((r,0),(1,2)),((n-r,r),(3,4))]:
            for t in ts:
                cost[edge(v,t)] += r
    nz = [(r,w) for r,w in enumerate(cost) if w]
    @lru_cache(maxsize=200000)
    def basis(z):
        piv, inds = {}, []
        while z:
            bit = z & -z
            z -= bit
            r = bit.bit_length()-1
            x = list(A[r])
            for j in range(k):
                h = x[j]%65521
                if not h:
                    continue
                if j not in piv:
                    inv=pow(h,-1,65521)
                    piv[j]=[(y*inv)%65521 for y in x[j:]]
                    inds.append(r)
                    break
                for l,y in enumerate(piv[j],j):
                    x[l] -= h*y
            if len(inds)==k:
                return tuple(inds)
        return ()
    def recover(s):
        h = {(0,0):0,(1,0):0,(0,1):0}
        for r in range(1,n):
            h[r+1,0]=2*h[r,0]-h[r-1,0]-s[edge((r,0),1)]-s[edge((r,0),2)]
            h[0,r+1]=2*h[0,r]-h[0,r-1]-s[edge((0,r),0)]-s[edge((0,r),5)]
        for i,j in V:
            if i and j:
                h[i,j]=h[i-1,j]+h[i,j-1]-h[i-1,j-1]-s[edge((i,j-1),2)]
        a=h[n-1,0]-h[n,0]
        b=a+h[1,n-1]-h[0,n]
        h={v:y+a*v[0]+b*v[1] for v,y in h.items()}
        assert tuple(h[v]+h[w]-h[x]-h[y] for v,w,x,y in rh)==s
        def side(P):
            dif=[h[y]-h[x] for x,y in zip(P,P[1:])]
            assert all(d>=0 and d%2==0 for d in dif) and dif==sorted(dif,reverse=True)
            return tuple(d//2 for d in dif)
        triple = (side([(r,0) for r in range(n+1)]),
                  side([(n-r,r) for r in range(n+1)]),
                  side([(0,r) for r in range(n+1)]))
        assert 2*sum(triple[2])==sum(w*s[r] for r,w in nz)
        return triple,tuple(h[v] for v in I)
    start=monotonic()
    nodes=0
    counts, records = {}, {}
    histogram=Counter()
    for mask in range(1,1<<k):
        if monotonic()-start>seconds:
            break
        root=tuple(sum(x for j,x in enumerate(row) if mask>>j&1)%2 for row in A)
        todo,seen=[root],set()
        while todo:
            s=todo.pop()
            if s in seen:
                continue
            seen.add(s)
            nodes+=1
            if sum(w*s[r] for r,w in nz)>2*size_bound:
                continue
            ids=basis(sum(1<<r for r in range(m) if not s[r]))
            if not ids:
                continue
            best=None
            for ps in pairs:
                ds=[s[a]-s[b] for a,b in ps]
                if min(ds)==max(ds):
                    continue
                children=[]
                for t in range(min(ds),max(ds)+1,2):
                    q=list(s)
                    for d,(a,b) in zip(ds,ps):
                        if t>d:
                            q[a]+=t-d
                        elif t<d:
                            q[b]+=d-t
                    if max(q)<=slack_bound:
                        children.append(tuple(q))
                key=(len(children),-max(ds)+min(ds))
                if best is None or key<best[0]:
                    best=key,children
            if best is not None:
                todo.extend(best[1])
                continue
            b,H=recover(s)
            assert all(h%2==(mask>>j&1) for j,h in enumerate(H))
            if b not in counts:
                counts[b]=lr(*b,limit=9)
                histogram[counts[b]]+=1
            c=counts[b]
            for label,key in [('smallest_size',(sum(b[2]),c,b)),
                              ('fewest_base_hives',(c,sum(b[2]),b))]:
                if label not in records or key<records[label][0]:
                    records[label]=(key,b,H,ids,s)
    else:
        mask=1<<k
    print("rank",n,"masks completed",mask-1,"nodes",nodes,
          "distinct balanced-leaf boundaries by min(c,9)",sorted(histogram.items()),flush=True)
    for label,(_,b,H,ids,s) in records.items():
        double=tuple(tuple(2*y for y in x) for x in b)
        det=sp.Matrix([A[r] for r in ids]).det()
        print(label,"partitions",b,"LR(1),LR(2)",(lr(*b),lr(*double)),
              "doubled vertex interior",H,"tight rhombi",ids,"det",det,
              "slacks",s,flush=True)

for n in (5,6):
    witnesses(n)
```
