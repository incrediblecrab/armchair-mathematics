```python
from functools import lru_cache as C
from math import comb
import random,time,itertools,numpy as np,sympy as sp
# Flag chains counted by restrictions to their largest proper flat.
@C(None)
def table(r):
    # direct sum with s coloops: transform flag f from rank b to b+s
    out={}
    for b in range(r+1):
        for s in range(r-b+1):
            n=b+s
            if n==0:continue
            groups=[[] for j in range(1<<(n-1))]
            for mask,ls in enumerate(groups):
                seq=[0]+[j for j in range(1,n) if (mask>>(j-1))&1]+[n]
                for J in itertools.combinations(range(1,n+1),s):
                    # J selects co-rank steps in full positions; only distribution among gaps counts.
                    if any(j in J and j-1 not in J and j-1 not in seq for j in J): continue
                    sub=0;z=1;k=s
                    for a,h in zip(seq,seq[1:]):
                        t=sum(a<j<=h for j in J)
                        z*=comb(k,t);k-=t
                        j=h-s+k
                        if 0<j<b:sub|=1<<(j-1)
                    ls.append((sub,z))
            out[b,s]=groups
    return out
def calc(edges,r):
    n=1<<r; size=int.bit_count
    # T[Z] = spanning tree weighted sum via decomposition at edge to component containing second vertex
    T=[0]*n;forest=[[0]*(r+1) for _ in range(n)];forest[0][0]=1;flags=[[1]];cache={}
    for Z in range(1,n):
        root=Z&-Z; rest=Z^root;k=size(Z)
        if not rest:T[Z]=1
        else:
            second=rest&-rest
            sub=rest
            while sub:
                if sub&second:
                    u=root.bit_length()-1
                    z=sum(edges[u][v] for v in range(r) if sub>>v&1)
                    T[Z]+=T[Z^sub]*T[sub]*z
                sub=(sub-1)&rest
        a=rest
        while True:
            d=size(a);h=T[root|a]
            for j in range(size(rest^a)+1):forest[Z][j+d]+=h*forest[rest^a][j]
            if not a:break
            a=(a-1)&rest
        f=[1]*(1<<(k-1))
        for m in range(1,len(f)):f[m]=0
        sub=Z
        while sub:
            Y=Z^sub;b=size(Y)
            for s,z in enumerate(forest[sub]):
                p=b+s
                if not z or not 0<p<k:continue
                if (Y,s) not in cache:
                    cache[Y,s]=[sum(flags[Y][i]*h for i,h in ls) for ls in table(r)[b,s]]
                for i,h in enumerate(cache[Y,s]):f[(1<<(p-1))+i]+=h*z
            sub=(sub-1)&Z
        flags.append(f)
    h=flags[-1][:]
    for j in range(r-1):
        for s in range(len(h)):
            if (s>>j)&1:h[s]-=h[s^(1<<j)]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s<<1):g[size(s)]+=h[-1-s]
    return g
random.seed(43);best=(10000,None);start=time.time()
for it in range(15000):
    r=random.choice([5,6,7,8])
    e=[[0]*r for i in range(r)]
    for i in range(r):
        for j in range(i):e[i][j]=e[j][i]=random.choice([0,0,1,1,2,7,101,8192,10**7])
    g=calc(e,r);a=(g[0]/g[-1])**(1/(len(g)-1))
    roots=np.sort(np.roots([z/g[0]*a**i for i,z in enumerate(g)][::-1]))
    if max(abs(roots.imag))>0.000001:
        print('bad',r,e,g);break
    sep=min(np.diff(roots)/abs(roots[1:]))
    if sep<best[0]:best=(sep,(r,e,g))
    if time.time()-start>175:break
print(it,best)
```
