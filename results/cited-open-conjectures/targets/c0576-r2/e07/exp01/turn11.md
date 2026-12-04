```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic

E=255
def sub(x,y): return x&y==x
def mask(s): return sum(1<<(i-1) for i in s)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x): return x.bit_count()+min(3,(E^x).bit_count())-int((E^x) in lines)-3
cl=[x|sum(1<<j for j in range(8) if not x>>j&1 and rk(x|1<<j)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3]; H=[K for K in F if rk(K)==4]
star={r:[K for K in H if sub(r,K)] for r in R}
def C(n,k):return comb(n,k) if n>=k else 0
# For a=8, h=4, bound V-256Q. All point contributions are nonpositive.
# T_r=a-c-sum_{H>r}(b_H-c) is in [0,a-c].
def linebound(c,k):
    return ((k-1)*(c**4-256*C(c,4))-256*C(c,3)
            +max(0,256*C(c,3)-4*c**3)*(8-c))
print("k_R histogram",Counter(map(len,star.values())))
for heavy in [(),(3,),(4,),(3,3),(3,4),(4,4)]:
    choices=[()] if not heavy else [(r,) for r in R] if len(heavy)==1 else [
        (r,s) for r in R for s in R if r!=s and cl[r|s]==E]
    maxdiff=-10**9
    for ss in choices:
        heights=dict(zip(ss,heavy))
        val=8**4-256*C(7,4)
        for r in R:
            if r in heights: val+=linebound(heights[r],len(star[r]));continue
            u=2
            for s,t in heights.items():
                if cl[r|s]!=E: u=min(u,4-t)
            if len(ss)==2 and all(cl[r|s]==E for s in ss):
                u=min(u,8-sum(heavy)) # spanning-triple anchor
            val+=max(linebound(c,len(star[r])) for c in range(u+1))
        maxdiff=max(maxdiff,val)
    print("a=8 h=4 heavy",heavy,"upper V-256Q",maxdiff,flush=True)
    assert maxdiff<0

# Exact internal-score maxima over the indicated finite relaxation.
for a,h in ((5,3),(6,4),(7,5),(8,5),(8,6)):
    e=a-h
    for T in map(mask,[(1,2,3,4),(1,2,3,8),(2,3,4,5,8)]):
        rs=[r for r in R if sub(r,T)]
        pairs=[p for p in F if rk(p)==2 and sub(p,T)]
        thru=[[j for j,p in enumerate(pairs) if sub(p,r)] for r in rs]
        for cap in ([2,h] if e==3 else [h]):
            extcost=(8 if cap==2 else 4) if e==3 else 0
            opts=[]
            for r in rs:
                row=[(0,0,())]
                for c in range(1,cap+1):
                    init=(e-1)*C(c,3); hs=[J for J in star[r] if J!=T]
                    if init:row.append((init,c,tuple((J,c) for J in hs)))
                    for d in range(2,min(e,h-c)+1):
                        bonus=C(d,2)*C(c,2)+C(d,3)*c
                        if bonus:
                            for K in hs:row.append((init+bonus,c,tuple((J,c+d*(J==K)) for J in hs)))
                opts.append(sorted(row,reverse=True))
            ub=[[max(v for v,c,bb in row if c<=j) for j in range(h+1)] for row in opts]
            best=0
            def walk(i,sc,mx,puse,bb):
                global best
                caps=[min([h-mx]+[h-puse[j] for j in thru[k]]) for k in range(i,len(rs))]
                if sc+sum(ub[k][u] for k,u in enumerate(caps,i))<=best:return
                if i==len(rs):
                    best=sc;return
                for v,c,ds in opts[i]:
                    if c>caps[0]:continue
                    if any(y+z>a+(e if rk(J&K)==3 else 0)
                           for J,y in ds for K,z in bb):continue
                    for j in thru[i]:puse[j]+=c
                    walk(i+1,sc+v,max(mx,c),puse,bb+ds)
                    for j in thru[i]:puse[j]-=c
            start=monotonic()
            walk(0,0,0,[0]*len(pairs),())
            qbound=C(a-1,4)-C(h,4)-extcost-best
            print("a,h,T,cap",a,h,lab(T),cap,"max internal cost",best,"ext <=",extcost,
                  "hence Q >=",qbound,"sec",round(monotonic()-start,2),flush=True)
            assert qbound>=0
```
