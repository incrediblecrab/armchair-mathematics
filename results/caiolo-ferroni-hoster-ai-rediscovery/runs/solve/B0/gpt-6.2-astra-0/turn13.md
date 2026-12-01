```python
from itertools import combinations, permutations, product
from math import comb
from collections import defaultdict, Counter

# Generate the simple rank-three matroids, keeping the first three points a basis.
def canonical(k,L):
    if not L:return ()
    groups=defaultdict(list)
    for i in range(k):
        groups[tuple(sorted(s.bit_count() for s in L if s>>i&1))].append(i)
    groups=[groups[g] for g in sorted(groups)]
    best=None
    for blocks in product(*(permutations(a) for a in groups)):
        p=[0]*k
        for j,i in enumerate(sum(blocks,())):p[i]=1<<j
        z=tuple(sorted(sum(p[i] for i in range(k) if s>>i&1) for s in L))
        if best is None or z<best:best=z
    return best
def extend(k,L):
    lines=list(L)+[a|b for a,b in combinations([1<<j for j in range(k)],2)
                         if not any((a|b)&~s==0 for s in L)]
    def walk(start,used,chosen):
        yield tuple(s for s in L if s not in chosen)+tuple(s|(1<<k) for s in chosen)
        for j in range(start,len(lines)):
            s=lines[j]
            if not s&used:yield from walk(j+1,s|used,chosen+(s,))
    return walk(0,0,())
Ls={3:[()]}
for k in range(3,8):
    out={}
    for L in Ls[k]:
        for LL in extend(k,L):
            key=canonical(k+1,LL)
            if key not in out:out[key]=LL
    Ls[k+1]=list(out.values())
print('simple rank-three counts:',[len(Ls[k]) for k in Ls],flush=True)

# Inflate the dual by loops and parallel classes. Compute all primal flats
# from the dual rank table using r_M(S)=|S|-r_dual+r_dual(E\S).
def comps(k,n):
    if k==0:
        if n==0:yield ()
    else:
        for i in range(1,n-k+2):
            for v in comps(k-1,n-i):yield (i,)+v

def compute(d,k,L,ns):
    n=8;full=(1<<n)-1
    rk=[min(i.bit_count(),d) for i in range(1<<k)]
    for s in L:
        u=s
        while u:
            rk[u]=min(rk[u],2);u=(u-1)&s
    cols=sum(([1<<i]*t for i,t in enumerate(ns)),[])+[0]*(n-sum(ns))
    supp=[0]*(full+1)
    for s in range(1,full+1):
        a=s&-s;supp[s]=supp[s^a]|cols[a.bit_length()-1]
    ranks=[s.bit_count()-d+rk[supp[full^s]] for s in range(full+1)]
    ftab={}
    for s,r in enumerate(ranks):
        z=full^s
        while z:
            a=z&-z
            if ranks[s|a]==r:break
            z^=a
        if z:continue
        if not r:ftab[s]=(1,);continue
        A=[0]*(r+1);B=[0]*(r+1)
        u=s
        while u:
            u=(u-1)&s
            if u not in ftab:continue
            f=ftab[u];e=r-ranks[u];sg=(-1)**e
            for i,v in enumerate(f):
                v*=sg
                if s==full:B[i+e]+=v
                for j in range(e+1):A[i+j]-=v
        ftab[s]=tuple(A)
    h=[v+w for v,w in zip(A,B)]
    assert h.pop()==0 and h==h[::-1]
    r=len(h);a=h[:];g=[]
    for i in range((r-1)//2+1):
        g.append(a[i])
        for j in range(r-2*i):a[i+j]-=g[-1]*comb(r-1-2*i,j)
    assert not any(a) and min(g)>0
    if len(g)==3:
        c,b,a=g;disc=b*b-4*a*c
    else:
        e,c,b,a=g
        disc=b*b*c*c-4*a*c**3-4*b**3*e-27*a*a*e*e+18*a*b*c*e
    return tuple(h),tuple(g),disc

stats=Counter();mins={};polys=defaultdict(set)
for d in range(4):
    for k in ([0] if d==0 else [1] if d==1 else range(d,9)):
        for L in (Ls[k] if d==3 else [()]):
            for N in range(k,9):
                for ns in comps(k,N):
                    h,g,D=compute(d,k,L,ns);r=8-d
                    stats[r]+=1;polys[r].add(h)
                    if r not in mins or D<mins[r]:mins[r]=D
                    if D<0:
                        print('counterexample: simple dual lines, multiplicities, loops, h, gamma, discriminant',d,k,L,ns,8-N,h,g,D,flush=True)
                        raise SystemExit
print('rank, cases, distinct polynomials, minimum discriminant:')
for r in sorted(stats):print(r,stats[r],len(polys[r]),mins[r])
```
