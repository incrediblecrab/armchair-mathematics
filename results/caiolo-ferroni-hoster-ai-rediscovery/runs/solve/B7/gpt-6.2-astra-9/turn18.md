```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from math import comb
from functools import lru_cache

# Enumerate simple matroids of rank at most 3 by their lines of size >=3.
# Add p by choosing pairwise disjoint old lines (including 2-point lines)
# that are to contain p. Keep representatives up to isomorphism.
def isotest(A,B,n):
    if A==B:return True
    sig=lambda L,i:tuple(sorted(s.bit_count() for s in L if s>>i&1))
    cl=defaultdict(list);cr=defaultdict(list)
    for i in range(n):cl[sig(A,i)].append(i);cr[sig(B,i)].append(i)
    if {s:len(v) for s,v in cl.items()}!={s:len(v) for s,v in cr.items()}:return False
    pairs=sorted(((v,cr[s]) for s,v in cl.items()),key=lambda z:len(z[0]))
    def rec(k,mp):
        if k==len(pairs):return True
        x,y=pairs[k]
        for perm in permutations(y):
            m=dict(mp);m.update(zip(x,perm))
            mask=sum(1<<j for j in m.values())
            a=sorted((s.bit_count(),sum(1<<j for i,j in m.items() if s>>i&1)) for s in A)
            if a==sorted((s.bit_count(),s&mask) for s in B) and rec(k+1,m):return True
        return False
    return rec(0,{})
def extend(L,n):
    lines=list(L)+[(1<<i)|(1<<j) for i in range(n) for j in range(i) if not any(s>>i&1 and s>>j&1 for s in L)]
    def walk(k,used,sel):
        yield tuple(sorted([s for s in L if s not in sel]+[s|(1<<n) for s in sel]))
        for j in range(k,len(lines)):
            s=lines[j]
            if not used&s:yield from walk(j+1,used|s,sel+[s])
    yield from walk(0,0,[])
def fam(n):
    rows=[[()]]
    for i in range(n):
        bank=defaultdict(list)
        for L in rows[-1]:
            for A in extend(L,i):
                key=tuple(sorted(tuple(sorted(s.bit_count() for s in A if s>>j&1)) for j in range(i+1)))
                if not any(isotest(A,B,i+1) for B in bank[key]):bank[key].append(A)
        rows.append([A for ls in bank.values() for A in ls])
    return rows
# Enumerate positive sizes of parallel classes. Unassigned elements are loops.
def comps(n,m):
    if not m:yield ();return
    for j in range(1,n-m+2):
        for s in comps(n-j,m-1):yield (j,)+s
def dualgamma(n,m,A,sizes):
    V=(1<<n)-1
    cls=[];a=0
    for sz in sizes:cls.append(((1<<sz)-1)<<a);a+=sz
    def rk(s):
        p=sum(1<<i for i,c in enumerate(cls) if c&s)
        if p.bit_count()<=2:return p.bit_count()
        return 2 if any(p&~t==0 for t in A) else 3
    r0=rk(V);r=n-r0
    R=[s.bit_count()+rk(V^s)-r0 for s in range(V+1)]
    flats=[s for s in range(V+1) if all(R[s|1<<j]>R[s] for j in range(n) if not s>>j&1)]
    F={};h=None
    for s in flats:
        d=R[s]
        if not d:F[s]=[1];continue
        row=[(d-R[t],p) for t,p in F.items() if not t&~s]
        h=[0]*(d+2)
        for gap,p in row:
            sign=(-1)**(gap+1)
            for k,v in enumerate(p):
                h[k]+=sign*v;h[k+gap+int(s!=V)]-=sign*v
        a=0
        for k in range(d+1):a+=h[k];h[k]=a
        F[s]=h[:d+1]
    h=h[:r];assert h==h[::-1]
    g=[]
    for k in range((r+1)//2):
        g.append(h[k])
        for j in range(r-2*k):h[j+k]-=g[-1]*comb(r-1-2*k,j)
    return g
N=8;rows=fam(N)
print("simple rank<=3 configurations",list(map(len,rows)))
ct=Counter();worst={}
for m,row in enumerate(rows):
    for A in row:
        for sizes in comps(N,m):
            g=dualgamma(N,m,A,sizes);d=len(g)-1
            if d==2:
                c,b,a=g;disc=b*b-4*a*c
            elif d==3:
                e,c,b,a=g;disc=b*b*c*c-4*a*c**3-4*b**3*e-27*a*a*e*e+18*a*b*c*e
            else:raise AssertionError(g)
            assert all(x>0 for x in g) and disc>0
            ct[d]+=1
            if d not in worst or disc<worst[d][0]:worst[d]=(disc,g)
print("exact checks (including duplicate parallel assignments)",dict(ct),"minimum discriminants",worst)
```
