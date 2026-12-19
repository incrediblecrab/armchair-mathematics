```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter

@cache
def balls(t, m):
    # F[u] = L(t+2u,u); B[u] = C(t+2u,u).
    F, B = [1], [1]
    for u in range(m):
        N, c = t+2*u, B[-1]
        F.append(4*F[-1] + (t-1)*c//(u+1))
        B.append(c*(N+1)*(N+2)//((u+1)*(t+u+1)))
    return F, B

def L(n,h):
    return sum(comb(n,j) for j in range(min(n,h)+1))

# Match each new row (i,e) only into its own old row (d-i,1-e).
# In these rows the shared-block common omissions can be zero, so the
# offsets 1,...,v above r have as their combined neighborhood exactly
# the first v levels r,r-1,...,r-v+1, clipped at zero. These are nested
# neighborhoods, hence checking every prefix is a weighted Hall certificate.
#
# At fixed v the largest ratio of X weights is at i=k+v-1 (e=1):
# the binomial factors C(d,i) cancel against C(d,d-i). Putting t=s-k,
# the resulting X ratio is L(p+2t+1,t+1-v)/L(p+2t+1,t+v).
# This ratio is nondecreasing in t. Indeed, increasing t by one multiplies
# each L(N,h) by 4 + [(N-2h-1)/(h+1)] C(N,h)/L(N,h). For the smaller h
# the bracket is nonnegative. On the nonnegative range both factors decrease
# in h (the latter by binomial log-concavity); above that range the correction
# is negative. Thus the worst k is the smallest feasible k=v. Only O(s)
# cumulative tests suffice for ALL overlap sizes, not O(s) separate cuts.
def all_k(p,q,s,r,fx,bx,by):
    x,y = p+2*s,q+2*r
    vmax = min((s+1)//2, y-r)
    # After d steps: num=L(x-d,s-d), den=L(x-d,s).
    num=den=fx
    cn=cd=bx
    hi=lo=by
    above=below=0
    worst=None
    bad=[]
    for d in range(1,2*vmax):
        N,h = x-d+1,s-d+1
        z=cn*(N-h)//N
        num=(num-z)//2
        cn=cn*h//N
        cd=cd*(N-s)//N
        den=(den+cd)//2
        if d%2==0:
            continue
        v=(d+1)//2
        hi=hi*(y-r-v+1)//(r+v)
        above+=hi
        below+=lo
        lo=lo*max(0,r-v+1)//(y-r+v)
        U,V=num*above,den*below
        if worst is None or U*worst[1]>V*worst[0]:
            worst=(U,V,v)
        if U>=V:
            bad.append(v)
        if x+y<80:
            assert num==L(x-d,s-d) and den==L(x-d,s)
            assert above==sum(comb(y,j) for j in range(r+1,r+v+1))
            assert below==sum(comb(y,j) for j in range(max(0,r-v+1),r+1))
    return worst,bad,vmax

ms=(11,21,40,81,160,321,640,1024,2048,4097)
ts=(2,3,7,17,64,257,1024)
stress={(2,2),(3,3),(2,31),(31,2),(2,257),(257,2),(2,2048),(2048,2),
        (16,83),(83,16),(257,257),(1024,1024),(997,1009),(1009,997),
        (37,4096),(4096,37)}
stats=Counter()
largest={}
exceptions=[]
nearest=None
small_example=None
for m in ms:
    pairs={(p,q) for p in ts for q in ts} if m<=640 else stress
    pairs=pairs|({(3,5)} if m==21 else set())
    for p,q in sorted(pairs):
        F,B=balls(p,m)
        G,H=balls(q,m)
        vals=[F[u]*G[m-u] for u in range(m+1)]
        opt=max(vals)
        stats["product problems"]+=1
        for s,w in enumerate(vals):
            if w!=opt:
                continue
            r=m-s
            if (p,q,s,r)==(2,2,9,9):
                continue
            worst,bad,vmax=all_k(p,q,s,r,F[s],B[s],H[r])
            stats["optimal splits"]+=1
            stats["prefix inequalities"]+=vmax
            stats["nonvacuous k"]+=s
            if not bad:
                stats["all k strictly ruled out"]+=s
                if s and (m not in largest or s>largest[m][0]):
                    largest[m]=(s,p,q,r)
            else:
                stats["splits not strictly certified"]+=1
                if len(exceptions)<15:
                    exceptions.append((p,q,s,r,bad[:12],worst[2],
                                       10**8*worst[0]//worst[1]))
            if worst:
                U,V,v=worst
                if nearest is None or U*nearest[1]>V*nearest[0]:
                    nearest=(U,V,(p,q,s,r,v))
                if (p,q,m)==(3,5,21):
                    small_example=(p,q,s,r,v,U,V,2*opt,Fraction(U,V))
    balls.cache_clear()

print("Universal-in-k Hall test at every optimal split in the search:",dict(stats))
print("Largest k strictly certified for each m: (k,p,q,r)",largest)
print("Failed/non-strict cases (p,q,s,r,first v's,worst v,floor(1e8*ratio)):",exceptions)
if nearest:
    U,V,par=nearest
    print("Largest prefix ratio (p,q,s,r,v):",par,
          "enclosure in units of 1e-10:",(10**10*U//V,(10**10*U+V-1)//V))
print("Exact example (p,q,s,r,worst v,new prefix,neighbor capacity,best product size,ratio):",small_example)
```
