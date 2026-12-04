```python
from math import comb
from functools import cache
from itertools import product, accumulate
from collections import defaultdict, Counter

@cache
def mac(v, i):
    if i == 0:
        return 0 if v == 0 else 1000
    ans = 0
    for j in range(i, 0, -1):
        if not v:
            break
        n = j
        while comb(n+1, j) <= v:
            n += 1
        v -= comb(n,j)
        ans += comb(n+1,j+1)
    return ans

def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k-d+1):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

def growth(i, a, b, strict):
    return b <= mac(a,i) - int(strict and i >= 3 and a > 0)

def heads(ds, fixed):
    p = ci(ds)
    s = len(p)-1
    @cache
    def succ(i,a):
        return tuple(b for b in range(p[i+1]+1)
                     if (i+1 not in fixed or fixed[i+1] == b)
                     and growth(i,a,b,True)
                     and growth(s-i-1,p[i+1]-b,p[i]-a,True))
    @cache
    def tails(i,a):
        if i == s:
            return 1
        mask = 0
        for b in succ(i,a):
            mask |= tails(i+1,b) << b
        return mask
    h = [(1,)]
    for i in range(4):
        h = [a+(b,) for a in h for b in succ(i,a[-1])]
    result = {}
    for a in h:
        mask = tails(4,a[-1]) << sum(a)
        if mask:
            result[a] = {n for n in range(sum(p)+1) if (mask>>n)&1}
    return result

P = heads((4,4,4),{1:3})
D = heads((2,4,4,4),{1:4,2:9})
T = heads((3,4,4,4),{1:4,2:10,3:19})
ranks = sorted(sum(t) for t,v in T.items() if 101 in v and sum(t)<=50)
print("CI profiles:", ci((4,4,4)), ci((2,4,4,4)), ci((3,4,4,4)))
print("component head counts:", len(P), len(D), "target quartic ranks:", ranks)

def join(shift):
    matches = defaultdict(list)
    for p,pn in P.items():
        hp = tuple(accumulate(p))
        for d,dn in D.items():
            hd = tuple(accumulate(d))
            possible = [n for n in pn if 101-n in dn]
            if not possible:
                continue
            cap = d if shift==1 else tuple(p[k]+(p[k-1] if k else 0) for k in range(5))
            for r in ranks:
                c = tuple(x+y-z for x,y,z in zip(hp,hd,(1,5,15,34,r)))
                if not all(0<=v<=min(cap[k],(k+1)**2) for k,v in enumerate(c)):
                    continue
                if not all(growth(i,c[i],c[i+1],False) for i in range(4)):
                    continue
                for n in possible:
                    matches[r,n].append((p,d,c))
    return matches

fw,rv = join(1),join(2)
print("forward/reverse head-size records:",sum(map(len,fw.values())),sum(map(len,rv.values())))
for r in ranks:
    ulist = sorted(n for (k,n) in fw if k==r)
    alist = sorted(n for (k,n) in rv if k==r)
    print("rank",r,"forward hyperplane sizes",ulist,"reverse off-quadric sizes",alist)
    # A=T\V(Q) is contained in U; B=T\V(L) is contained in E=T intersect V(Q).
    # Common Artinian reduction gives degreewise quotient inequalities.
    sizepairs=[]
    example=None
    for u,a in product(ulist,alist):
        if not 0<=u-a<=32:
            continue
        found=False
        for p,b,c in fw[r,u]:
            for q,e,g in rv[r,a]:
                if all(x<=y for x,y in zip(q,p)) and all(x<=y for x,y in zip(b,e)):
                    if u==a and (q!=p or b!=e):
                        continue
                    if any(sum(p[:k])-sum(q[:k])>u-a or
                           sum(e[:k])-sum(b[:k])>u-a for k in range(1,6)):
                        continue
                    found=True
                    if example is None:
                        example=(u,a,p,b,c,q,e,g)
                    break
            if found:
                break
        if found:
            sizepairs.append((u,a))
    print("coupled size-pair count",len(sizepairs),"overlap histogram",
          sorted(Counter(u-a for u,a in sizepairs).items()),"first head witness",example)
```
