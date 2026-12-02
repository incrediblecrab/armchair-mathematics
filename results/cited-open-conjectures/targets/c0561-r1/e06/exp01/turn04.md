```python
from itertools import permutations
from fractions import Fraction as F
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Split 9=6+3. Use the actual number k of outside coordinates present.
# l,r are the predecessor/successor chain depths in the outside pattern set.
def lattice(n):
    M=1<<n
    lo=[sum(1<<a for a in range(M) if a&q==a) for q in range(M)]
    hi=[sum(1<<a for a in range(M) if a&q==q) for q in range(M)]
    cells=[[sum(1<<a for a in range(M) if a&q==t)
            for t in range(M) if t&q==t] for q in range(M)]
    return lo,hi,cells
def members(A):
    while A:
        z=A&-A
        yield z.bit_length()-1
        A-=z
g=[[F(sum(all(6-2*s+i>=2*sum(x<t for x in p[:i]) for i in (1,2,3))
          for p in permutations(range(3))),6) for t in range(4)] for s in range(4)]
print("continuations",[[str(x) for x in row] for row in g],flush=True)

types=[(s,k,l,r) for s in (2,3) for k in range(4)
       for l in range(k+1) for r in range(4-k) if l+r]
idx={t:i for i,t in enumerate(types)}
N=len(types)
rows={}
def bound(row,rhs):
    key=tuple(row)
    if rhs<rows.get(key,rhs+1): rows[key]=rhs
for s,k,l,r in types:
    for L,R in ((l+1,r),(l,r+1)):
        if (s,k,L,R) in idx:
            row=[0]*N
            row[idx[s,k,l,r]]=1
            row[idx[s,k,L,R]]=-1
            bound(row,0)
lo,hi,c=lattice(3)
for P in range(1,256):
    U=list(members(P))
    h=[0]*4
    for q,cells in enumerate(c):
        if all(P&z for z in cells): h[q.bit_count()]+=1
    L,R={},{}
    for u in U: L[u]=max((1+L[v] for v in U if v!=u and u&v==v),default=0)
    for u in reversed(U): R[u]=max((1+R[v] for v in U if v!=u and u&v==u),default=0)
    for s in (2,3):
        loss=len(U)-sum(x*y for x,y in zip(g[s],h))
        if loss<=0: continue
        row=[0]*N
        for u in U:
            if L[u]+R[u]: row[idx[s,u.bit_count(),L[u],R[u]]]-=6
        bound(row,-int(6*loss))
outside=len(rows)

lo,hi,c=lattice(5)
ant=[]
up={}
def visit(A,free,above):
    ant.append(A)
    up[A]=above
    while free:
        z=free&-free; free-=z
        a=z.bit_length()-1
        visit(A|z,free&~(lo[a]|hi[a]),above|hi[a])
visit(0,(1<<32)-1,0)
assert len(ant)==7581
perms=[]
for p in permutations(range(5)):
    im=[sum(1<<p[j] for j in members(a)) for a in range(32)]
    tables=[]
    for off in range(0,32,8):
        tab=[0]*256
        for j in range(1,256):
            tab[j]=tab[j&(j-1)] | (1<<im[off+(j&-j).bit_length()-1])
        tables.append(tab)
    perms.append(tables)
def act(T,A):
    a,b,c,d=T
    return a[A&255]|b[(A>>8)&255]|c[(A>>16)&255]|d[A>>24]

lo,hi,c=lattice(6)
W=[60,50,36,15]
seen=set(); cases=total=0
worst_by_slack={}
for A in sorted(ant):
    if A in seen: continue
    orbit={act(T,A) for T in perms}
    seen.update(orbit)
    stab=[T for T in perms if act(T,A)==A]
    done=set()
    for B in ant:
        if B&up[A] or B in done: continue
        orbB={act(T,B) for T in stab}
        done.update(orbB)
        total+=len(orbit)*len(orbB)
        cases+=1
        H=A|(B<<32)
        down=above=0
        for a in members(H): down|=lo[a]; above|=hi[a]
        slack=-60*H.bit_count()
        profiles=Counter()
        for q,zs in enumerate(c):
            s=q.bit_count()
            if s>3 or not all(z&H for z in zs): continue
            slack+=W[s]
            if s>=2:
                l=min(3,min((z&~down).bit_count() for z in zs))
                r=min(3,min((z&~above).bit_count() for z in zs))
                profiles[s,l,r]+=1
        for k in range(4):
            row=[0]*N
            for (s,l,r),v in profiles.items():
                key=(s,k,min(l,k),min(r,3-k))
                if key in idx: row[idx[key]]+=W[s]*v
            bound(row,slack)
            key=tuple(row)
            if key not in worst_by_slack or slack<worst_by_slack[key][0]:
                worst_by_slack[key]=(slack,H,k)
assert total==7828354
print("6-point representatives, labeled, outside rows, combined rows:",cases,total,outside,len(rows),flush=True)
mat=list(rows)
rhs=list(rows.values())
p=linprog(np.ones(N),A_ub=mat,b_ub=rhs,bounds=(0,None),method="highs")
print("charge LP:",p.message)
if p.success:
    sol=[F(float(x)).limit_denominator(10**6) for x in p.x]
    assert all(x>=0 for x in sol)
    assert all(sum(x*y for x,y in zip(row,sol))<=b for row,b in rows.items())
    print("exact nonzero charges",[(t,str(x)) for t,x in zip(types,sol) if x])
else:
    p=linprog([0]*N+[1],A_ub=[list(row)+[-int(row in worst_by_slack)] for row in mat],
              b_ub=rhs,bounds=(0,None),method="highs")
    if p.success:
        sol=[F(float(x)).limit_denominator(100000) for x in p.x]
        print("relaxation in sixtieths",str(sol[-1]),"nonzero charges",
              [(t,str(x)) for t,x in zip(types,sol) if x])
        failures=[]
        for row,(b,H,k) in worst_by_slack.items():
            loss=sum(x*y for x,y in zip(row,sol))-b
            if loss>0: failures.append((loss,k,list(members(H))))
        print("failed reduced rows",len(failures),"largest",sorted(failures,reverse=True)[:12])
```
