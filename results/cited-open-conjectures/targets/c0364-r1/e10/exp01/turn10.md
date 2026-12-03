```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib, json, time

flags=((4,5,6),(4,5,7),(4,5,8),(5,6,7),(5,6,8))

# Independent completion check: impose the skew inequalities in reverse
# order, and compare the resulting primitive *arrays*, before projection.
def generators(flag,reverse):
    p,q,r=flag
    slots=[(i,j) for i in range(3,9) for j in range(3,min(i,7)+1)]
    ix={s:k for k,s in enumerate(slots,6)}
    n=6+len(slots)
    def array(x):
        m=sum(x[ix[t,3]] for t in range(3,9))
        a=[[0]*9 for _ in range(9)]
        a[1][1]=a[2][2]=m-x[0]
        a[p][1]=a[q][2]=x[0]
        for (i,j),k in ix.items(): a[i][j]=x[k]
        return a
    def lift(x):
        a=array(x)
        fixed=[a[r][3]-x[0],a[1][1]]
        for j in range(4,8):
            for i in range(j,9):
                fixed.append(sum(a[t][j-1] for t in range(1,i))-sum(a[t][j] for t in range(1,i+1)))
        skew=[x[i-3]+sum(a[i-1][1:j])-sum(a[i][1:j+1])
              for i in range(4,9) for j in range(1,i+1)]
        return tuple(x+fixed+(skew[::-1] if reverse else skew)),n+len(fixed)
    G=[]
    for i in range(1,6):
        x=[0]*n;x[i]=1;G.append(lift(x)[0])
    for size in range(3,8):
        for t in combinations(range(1,9),size):
            h=int(t[:3]==flag)
            if not h and not(t[:2]==(1,2) and t[2]<=r):continue
            x=[0]*n;x[0]=h
            for j in range(3,size+1):x[ix[t[j-1],j]]+=1
            g,first=lift(x);G.append(g)
    for k in range(first,len(G[0])):
        if min(g[k] for g in G)>=0:continue
        queue=defaultdict(set)
        for g in G:queue[sum(g[:n])].add(g)
        sides={-1:[],0:[],1:[]}
        while queue:
            for g in sorted(queue.pop(min(queue))):
                s=(g[k]>0)-(g[k]<0)
                def dominated(t):
                    return s*t[k]<=s*g[k] and all(a<=b for a,b in zip(t[:k],g[:k]))
                if any(map(dominated,sides[0])) or (s and any(map(dominated,sides[s]))):continue
                if s:
                    for t in sides[-s]:
                        if g[0]+t[0]<=1:
                            u=tuple(a+b for a,b in zip(g,t))
                            queue[sum(u[:n])].add(u)
                sides[s].append(g)
        G=sides[0]+sides[1]
    raw=sorted(g[:n] for g in G)
    proj=[set(),set()]
    for x in raw:
        a=array(x)
        L=[0]*8
        for i in range(6,1,-1):L[i]=L[i+1]+x[i-1]
        L[0]=L[1]=L[2]
        M=[sum(a[t][j] for t in range(j,9)) for j in range(1,9)]
        N=[l+sum(row) for l,row in zip(L,a[1:])]
        proj[x[0]].add((tuple(L),tuple(M),tuple(N)))
    return raw,proj

# Count by adding whole horizontal strips in increasing letter order.
# This is independent of the right-to-left cell recursion used in coverage.
@lru_cache(None)
def strip_count(L,M,N):
    n=len(L)
    @lru_cache(None)
    def visit(k,shape,prev):
        if k==n or M[k]==0:return int(shape==N)
        caps=[min(N[i],shape[i-1] if i else N[i])-shape[i] if i>=k else 0
              for i in range(n)]
        tail=[0]*(n+1)
        for i in range(n-1,-1,-1):tail[i]=caps[i]+tail[i+1]
        if tail[0]<M[k]:return 0
        row=[0]*n
        def choose(i,used,budget):
            if i==n:
                if used!=M[k]:return 0
                return visit(k+1,tuple(x+y for x,y in zip(shape,row)),tuple(row))
            # At the end of reading the k+1 entries in row i, all matching
            # k entries must already have been read in strictly earlier rows.
            top=min(caps[i],M[k]-used,budget-used if k else M[k])
            ans=0
            for v in range(max(0,M[k]-used-tail[i+1]),top+1):
                row[i]=v
                ans+=choose(i+1,used+v,budget+prev[i])
            return ans
        return choose(0,0,0)
    return visit(0,L,(0,)*n)

allB=set();catalog=[]
for f in flags:
    start=time.monotonic()
    raw,U=generators(f,False)
    rev,V=generators(f,True)
    assert raw==rev and U==V
    hist=Counter(strip_count(*B) for B in U[1])
    assert 0 not in hist
    allB.update(U[1])
    catalog.append([f,raw,[[B,strip_count(*B)] for B in sorted(U[1])]])
    print(f,"raw bases agree in reverse order; exact height-one boundary coefficient histogram",
          sorted(hist.items()),"seconds",round(time.monotonic()-start,2),flush=True)
print("distinct height-one boundaries across all flags",len(allB),
      "exact histogram",sorted(Counter(strip_count(*B) for B in allB).items()))
print("raw array generators + exact counts SHA256",
      hashlib.sha256(json.dumps(catalog,separators=(',',':')).encode()).hexdigest())

examples=(
((5,5,5,3,1,1,0,0),(5,5,5,5,3,2,1,0),(9,9,8,7,5,5,2,1)),
((6,6,6,5,3,2,0,0),(5,5,5,2,1,1,1,0),(10,10,9,6,6,3,2,2)),
((7,7,7,6,4,4,3,0),(5,5,5,4,4,1,1,0),(11,11,11,9,8,5,4,4)),
((5,5,5,5,2,2,1,0),(9,9,9,6,5,4,4,0),(13,13,10,9,9,8,5,4)),
((8,8,8,6,5,4,3,0),(5,5,5,3,2,2,2,0),(12,12,9,9,9,6,5,4)))
def words(L,M,N):
    grid=[[0]*w for w in N];used=[0]*8
    cells=[(i,j) for i in range(8) for j in range(N[i]-1,L[i]-1,-1)]
    def rec(t):
        if t==len(cells):
            yield tuple(tuple(row[l:]) for l,row in zip(L,grid));return
        i,j=cells[t]
        low=grid[i-1][j]+1 if i else 1
        high=grid[i][j+1] if j+1<N[i] else i+1
        for v in range(low,high+1):
            k=v-1
            if used[k]==M[k] or (k and used[k]==used[k-1]):continue
            grid[i][j]=v;used[k]+=1
            yield from rec(t+1)
            used[k]-=1;grid[i][j]=0
    yield from rec(0)
for f,B in zip(flags,examples):
    buckets=defaultdict(list)
    for T in words(*B):
        key=(next(i for i,row in enumerate(T[2:],3) if 1 in row),
             next(i for i,row in enumerate(T[2:],3) if 2 in row),
             max(i for i,row in enumerate(T,1) if 3 in row))
        buckets[key].append('/'.join(''.join(map(str,row)) or '-' for row in T))
    assert strip_count(*B)==sum(map(len,buckets.values()))==9 and f in buckets
    print("screened example",f,"total",strip_count(*B),"by class",sorted((k,len(v)) for k,v in buckets.items()))
    if f==(4,5,6):
        print("explicit nine tableaux for",B)
        for k,ts in sorted(buckets.items()):
            for T in ts:print(k,T)
```
