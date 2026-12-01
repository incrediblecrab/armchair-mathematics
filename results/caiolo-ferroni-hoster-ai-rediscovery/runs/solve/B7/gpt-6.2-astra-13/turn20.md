```python
from itertools import permutations, product, combinations
from functools import cache
from collections import Counter
from math import comb
import time
# Canonicalize simple rank <=3 configurations by permuting only within
# incidence-degree classes, suppressing twins that occur in the same lines.
@cache
def canon(k,L):
    groups={}
    for i in range(k):
        inc=tuple(x for x in L if x>>i&1)
        sig=tuple(sorted(x.bit_count() for x in inc))
        groups.setdefault(sig,{}).setdefault(inc,[]).append(i)
    choices=[]
    for _,by in sorted(groups.items()):
        g=sum(by.values(),[])
        if len(by)==1:choices.append((g,));continue
        pos={x:p for p,cl in enumerate(by.values()) for x in cl}
        left=[list(cl) for cl in by.values()]
        def seq(prefix):
            if len(prefix)==len(g):yield tuple(prefix);return
            for cl in left:
                if cl:
                    i=cl.pop()
                    yield from seq(prefix+[i])
                    cl.append(i)
        choices.append(tuple(seq([])))
    ans=None
    for blocks in product(*choices):
        new=[0]*k
        for j,i in enumerate(i for cl in blocks for i in cl):new[i]=1<<j
        z=tuple(sorted(sum(new[i] for i in range(k) if x>>i&1) for x in L))
        if ans is None or z<ans:ans=z
    return ans
def extend(k,fams):
    nxt=set()
    for L in fams:
        lines=list(L)
        for i,j in combinations(range(k),2):
            x=(1<<i)|(1<<j)
            if not any(x&l==x for l in L):lines.append(x)
        def rec(at,used,S):
            z=tuple(sorted([l for l in L if l not in S]+[l|(1<<k) for l in S]))
            nxt.add(canon(k+1,z))
            for j in range(at,len(lines)):
                if not lines[j]&used:rec(j+1,used|lines[j],S+(lines[j],))
        rec(0,0,())
    return nxt
fam=[{()}];ts=time.monotonic()
for k in range(9):
    fam.append(extend(k,fam[-1]))
    print("config",k+1,len(fam[-1]),round(time.monotonic()-ts,1),flush=True)
# Rank function by transversals, then enumerate flats of the dual at once.
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def gamma(rk,n):
    E=(1<<n)-1;r=rk[E]; flats=[s for s in range(E+1) if all(rk[s|1<<j]>rk[s] for j in range(n) if not s>>j&1)]
    f={};h=None
    for t in flats:
        if t==0:f[t]=(1,);continue
        u=rk[t];h=[0]*(1+(u-(t==E))//2)
        for s,A in f.items():
            if s&t!=s:continue
            d=u-rk[s]
            for k,c in enumerate(Z(d-(t==E))):
                w=(-1)**(d+1)*c
                for j,a in enumerate(A):h[k+j]+=w*a
        f[t]=tuple(h)
    return tuple(h)
def comps(n,k):
    if k==0:
        if n==0:yield ()
        return
    for i in range(1,n-k+2):
        for p in comps(n-i,k-1):yield (i,)+p
def search(n):
    from fractions import Fraction
    polys={}; seen=Counter()
    for k in range(n+1):
        for L in fam[k]:
            if k>=2 and len(L)==1 and L[0]==(1<<k)-1 and k==2:continue
            d=min(3,k)
            if len(L)==1 and L[0]==(1<<k)-1:d=2
            r=n-d
            if r<5:continue
            rho=[]
            for s in range(1<<k):
                rho.append(min(2,s.bit_count()) if s.bit_count()<3 or any(s&l==s for l in L) else 3)
            for m in range(k,n+1):
                for v in comps(m,k):
                    # Only one assignment per orbit of identical incidence vectors.
                    if any(v[i]>v[j] and all(((l>>i)^(l>>j))&1==0 for l in L) for i in range(k) for j in range(i+1,k)):continue
                    groups=sum(([1<<j]*b for j,b in enumerate(v)),[])+[0]*(n-m)
                    E=(1<<n)-1
                    masks=[0]*(1<<n)
                    for s in range(1,E+1):masks[s]=masks[s&(s-1)]|groups[(s&-s).bit_length()-1]
                    if any(rho[masks[E^3<<0]]<0 for _ in ()):continue
                    if any(rho[masks[E^(1<<i)^(1<<j)]]!=d for i,j in combinations(range(n),2)):continue
                    rk=[s.bit_count()+rho[masks[E^s]]-d for s in range(E+1)]
                    g=gamma(rk,n);polys.setdefault(r,set()).add(g);seen[r]+=1
    import sympy as sp
    x=sp.symbols('x')
    for r,gs in sorted(polys.items()):
        bad=[]
        for g in gs:
            p=sp.Poly.from_list(list(reversed(g)),x)
            if any(f.count_roots(-sp.oo,0)!=f.degree() for f,e in p.sqf_list()[1]):bad.append(g)
        print(n,r,"distinct gamma",len(gs),"bad",bad[:1],flush=True)
for n in [5,6,7,8,9]:
    search(n)
```

