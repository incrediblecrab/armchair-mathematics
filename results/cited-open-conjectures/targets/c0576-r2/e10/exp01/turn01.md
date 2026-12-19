```python
from itertools import combinations as C, product
from math import comb
from collections import Counter

def mul(x,y):
    s=0
    while y:
        if y&1: s^=x
        x=(x<<1)^ (19 if x&8 else 0)
        y>>=1
    return s
def fourth(x):
    return mul(mul(x,x),mul(x,x))
E=tuple(range(17))
T=frozenset([16]+[x for x in range(16) if fourth(x)==x])
shift=tuple([x^1 for x in range(16)]+[16])
frob=tuple([fourth(x) for x in range(16)]+[16])
inv=tuple([16]+[next(y for y in range(16) if mul(x,y)==1) for x in range(1,16)]+[0])
scale=tuple([mul(2,x) for x in range(16)]+[16])
def image(S,g): return frozenset(g[x] for x in S)
def orbit(S,gs):
    seen={S}; stack=[S]
    while stack:
        X=stack.pop()
        for g in gs:
            Y=image(X,g)
            if Y not in seen:
                seen.add(Y); stack.append(Y)
    return seen
K=lambda S:tuple(sorted(S))
H=sorted(orbit(T,[shift,scale,inv]),key=K)
L=[frozenset(x) for x in C(E,2)]
inc=[[i for i,h in enumerate(H) if l<=h] for l in L]
inH=[[j for j,l in enumerate(L) if l<=h] for h in H]
assert len(H)==68 and all(len(u)==5 for u in inc)
assert len({s for h in H for s in C(sorted(h),3)})==comb(17,3)
t=H.index(T)
orbs=sorted({tuple(sorted(H.index(X) for X in orbit(h,[shift,frob]))) for h in H})
O=[o for o in orbs if len(H[o[0]]&T)==2]
print('T',K(T),'plane orbit sizes',Counter(map(len,orbs)),'secant orbit sizes',list(map(len,O)))
# Above height two a plane must be a secant of T: [empty,E] or
# [p,E] gives b_H+b_T<=a for intersections of size zero or one.
# For a secant exceeding two, its intersection line must be positive;
# the other three circles through the line then have height at least one.
# Hence b_H<=3 and there is at most one such circle per pair of T.
def choices(j,used,S,nmin):
    if j==len(O):
        if len(S)>=nmin: yield S
        return
    yield from choices(j+1,used,S,nmin)
    o=O[j]; u={H[i]&T for i in o}
    if len(u)==len(o) and not u&used:
        yield from choices(j+1,used|u,S+list(o),nmin)
def minimal(a,S):
    b=[0]*68; b[t]=a-2
    for i in S: b[i]=3
    while True:
        B=[sum(b[i] for i in u) for u in inc]
        if max(B)>a+4: return 'line cap',None
        c=[int(v>a) for v in B]
        nb=[max(b[i],max(sum(c[j] for j in inH[i] if p in L[j]) for p in h)) for i,h in enumerate(H)]
        if nb[t]>a-2 or any(nb[i]>(3 if i in S else 2) for i in range(68) if i!=t):
            return 'point-plane',None
        if b==nb: break
        b=nb
    for p in E:
        N={next(iter(l-{p})) for j,l in enumerate(L) if c[j] and p in l}
        R=a-len(N)
        d=[(h-{p},max(0,b[i]-len(h&N))) for i,h in enumerate(H) if p in h]
        if R<0 or max(v for h,v in d)>R or any(not h&k and u+v>R for (h,u),(k,v) in C(d,2)):
            return 'point packing',None
    return 'survive',(b,c)
for a in [5,6,7]:
    cnt=Counter(); ex={}
    for S in choices(0,set(),[],comb(a-2,2)+1):
        k,bc=minimal(a,S)
        cnt[len(S),k]+=1
        if bc and len(S) not in ex: ex[len(S)]=S
    print(a,sorted(cnt.items()),'examples',ex,flush=True)
```
