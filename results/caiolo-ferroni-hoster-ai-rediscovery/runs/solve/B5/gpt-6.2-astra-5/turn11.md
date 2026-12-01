```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb

# Enumerate all simple rank-at-most-three geometries by their lines of size >=3.
# Add the new point to a matching of old lines (including two-point lines).
@lru_cache(None)
def canon(n,long):
    if not long:return ()
    groups={}
    for i in range(n):
        sig=tuple(sorted(a.bit_count() for a in long if a>>i&1))
        groups.setdefault(sig,[]).append(i)
    parts=[groups[s] for s in sorted(groups)]
    orders=[list(permutations(a)) for a in parts]
    best=None
    for tup in product(*orders):
        mp=[0]*n
        for j,i in enumerate(i for p in tup for i in p):mp[i]=1<<j
        def trans(a):
            b=0
            while a:
                v=a&-a;b|=mp[v.bit_length()-1];a^=v
            return b
        z=tuple(sorted(map(trans,long)))
        if best is None or z<best:best=z
    return best
types=[{()}]
for n in range(8):
    nxt=set()
    for lines in types[-1]:
        pairs=[(1<<i)|(1<<j) for i,j in combinations(range(n),2)]
        all_lines=list(lines)+[p for p in pairs if all(a&p!=p for a in lines)]
        def gen(i,used,chosen):
            new=(1<<n)
            nxt.add(canon(n+1,tuple(sorted((set(lines)-set(chosen))|{a|new for a in chosen}))))
            for k in range(i,len(all_lines)):
                a=all_lines[k]
                if not a&used:gen(k+1,used|a,chosen+(a,))
        gen(0,0,())
    types.append(nxt)
print("Simple line-system types, including rank <3:",[len(t) for t in types])

# Independent computation on the full rank oracle by the Mobius chain recursion.
def H(w,lines,dualrank):
    n=8;full=255;k=len(w)
    point=[]
    for j,c in enumerate(w):point += [1<<j]*c
    point+=[0]*(n-len(point))
    masks=[0]*(full+1);rankN=[0]*(full+1)
    for a in range(1,full+1):
        v=a&-a;s=masks[a^v]|point[v.bit_length()-1];masks[a]=s
        d=min(s.bit_count(),dualrank)
        rankN[a]=2 if d==3 and any(s&t==s for t in lines) else d
    assert rankN[full]==dualrank
    rk=[s.bit_count()-dualrank+rankN[s^full] for s in range(full+1)]
    flats=[a for a in range(full+1) if all(rk[a|1<<j]>rk[a] for j in range(n) if not a>>j&1)]
    bot=flats[0];mu={};hs={}
    for t in flats:
        low=[s for s in flats if s&t==s and s!=t]
        mu[t,t]=1
        for s in low:
            mu[s,t]=-sum(mu[s,u] for u in low if s&u==s)
        r=rk[t];pol=[(-1)**r*mu[bot,t]]+[0]*max(0,r-1)
        for s in low:
            d=r-rk[s];m=(-1)**d*mu[s,t]
            for i,b in enumerate(hs[s]):
                for j in range(1,d):pol[i+j]+=b*m
        hs[t]=pol
    return hs[full]
@lru_cache(None)
def check(p):
    d=len(p)-1;assert p==p[::-1]
    g=[]
    for i in range(d//2+1):
        g.append(p[i]-sum(g[j]*comb(d-2*j,i-j) for j in range(i)))
    assert min(g)>=0 and g[0]>0
    while len(g)>1 and not g[-1]:g.pop()
    if len(g)<3:return True
    c,b,a=g[:3]
    if len(g)==3:return b*b>=4*a*c
    d=g[3]
    return a*a*b*b-4*d*b**3-4*a**3*c-27*d*d*c*c+18*d*a*b*c>=0
def multiplicities(k,available):
    if not k:yield ();return
    for c in range(1,available-k+2):
        for tail in multiplicities(k-1,available-c):yield (c,)+tail
counts=Counter();seen=Counter()
for k in range(9):
    for lines in types[k]:
        rank=min(k,3)
        if rank==3 and (1<<k)-1 in lines:rank=2
        for w in multiplicities(k,8):
            p=tuple(H(w,lines,rank));counts[8-rank]+=1
            seen[8-rank,p]+=1
            if not check(p):
                print("BAD matroid dual to weighted point-line system:",w,lines,rank,p);raise SystemExit
print("Exhaustive at n=8, counting redundant parallel-weight assignments:",dict(counts))
print("Distinct H by rank:",dict(Counter(r for r,p in seen)))
print("All exact discriminants nonnegative.")
```
