```python
from math import comb
from functools import cache
from collections import Counter

@cache
def mac(v,i):
    if i == 0:
        return 1000 if v else 0
    z = 0
    for j in range(i,0,-1):
        if not v:
            break
        n = j
        while comb(n+1,j) <= v:
            n += 1
        v -= comb(n,j)
        z += comb(n+1,j+1)
    return z

def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k-d+1):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

def good(i,a,b):
    return b <= mac(a,i) - int(i>=3 and a>0)

@cache
def nexts(ds,k,a):
    h = ci(ds)
    s = len(h)-1
    if k>=s:
        return (0,)
    return tuple(b for b in range(h[k+1]+1) if good(k,a,b)
                 and good(s-k-1,h[k+1]-b,h[k]-a))

P=(4,4,4)
B=(2,4,4,4)
T=(3,4,4,4)
targets=[]
def targ(t):
    k=len(t)-1
    if k==11:
        if sum(t)==101:
            targets.append(t)
        return
    for v in nexts(T,k,t[-1]):
        if k==3 and sum(t)+v>50:
            continue
        if sum(t)+v<=101<=sum(t)+v+sum(ci(T)[k+2:]):
            targ(t+(v,))
targ((1,4,10,19))
print("full target profiles by quartic rank:",sorted(Counter(sum(t[:5]) for t in targets).items()),flush=True)

# Look first for a full witness with zero overlap. The two partitions then
# agree, and BOTH quotient bounds must hold for the very same C in ALL degrees.
@cache
def extend(pd,bd,secondary,rem,p,b,c):
    if not rem:
        return () if c==0 else None
    k=12-len(rem)
    for x in nexts(pd,k-1,p):
        if k==1 and x!=3:
            continue
        if secondary and ((k==2 and (x<6)!=(pd[0]==2))
                          or (k==3 and pd[0]!=2 and (x<10)!=(pd[0]==3))):
            continue
        for y in nexts(bd,k-1,b):
            if (k==1 and y!=4) or (k==2 and y!=9):
                continue
            if secondary and k==3 and (y<16)!=(bd[1]==3):
                continue
            z=c+x+y-rem[0]
            if not 0<=z<=min(y,x+p,(k+1)**2,mac(c,k-1)):
                continue
            rest=extend(pd,bd,secondary,rem[1:],x,y,z)
            if rest is not None:
                return ((x,y,z),)+rest
    return None

for secondary in (False,True):
    # The second pass is an additional screen for irreducible Q: an extra
    # cubic on B is coprime to Q. A lower-degree equation on U similarly
    # shortens the hyperplane link. The first pass does not assume this.
    print("shortened links:",secondary,flush=True)
    for r in sorted(set(sum(t[:5]) for t in targets)):
        witness=None
        for t in targets:
            if sum(t[:5])!=r:
                continue
            for pd in (((2,4,4),(3,4,4),P) if secondary else (P,)):
                for bd in (((2,3,4,4),B) if secondary else (B,)):
                    w=extend(pd,bd,secondary,t[1:],1,1,1)
                    if w is not None:
                        p,b,c=map(tuple,zip(*(((1,1,1),)+w)))
                        assert sum(p)+sum(b)==101 and all(
                            sum(p[:i+1])+sum(b[:i+1])-c[i]==sum(t[:i+1]) for i in range(12))
                        witness=(pd,bd,sum(p),sum(b),p,b,c,t)
                        break
                if witness:
                    break
            if witness:
                break
        print("rank",r,"(P link,B link,|U|,|B|,delta_U,delta_B,C,delta_T):",witness,flush=True)
        extend.cache_clear()
```
