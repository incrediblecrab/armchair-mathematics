```python
from itertools import combinations, permutations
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
R=[r for r in F if rk(r)==3]; H=[h for h in F if rk(h)==4]
star={r:[h for h in H if sub(r,h)] for r in R}
def C(n,k):return comb(n,k) if n>=k else 0
# Certify the spanning-triple cut independently, allowing arbitrary repairs.
anchor=Counter()
for triple in combinations(R,3):
    if any(cl[r|s]!=E for r,s in combinations(triple,2)):continue
    for A in F:
        if any(rk(A&r)>2 for r in triple):continue
        joins=[cl[A|r] for r in triple]
        if all((j&k)==A for j,k in combinations(joins,2)):
            anchor[rk(A)]+=1
            break
    else:raise AssertionError(triple)
print("spanning triples with a certified anchor:",sum(anchor.values()),flush=True)
# For h>=5 and a-h>=2 there are exactly three possible (a,h).
# Test all internal heights, including h itself and the no-heavy case.
# The unsigned internal cost for r<=T is
# (e-1) C(c,3) + sum_J [C(d_J,2)C(c,2)+C(d_J,3)c].
# Here e=a-h<=3 and d_J=b_J-c is nonnegative with sum_J d_J<=e.
# Only one J can yield a bonus. The remaining exterior cost is zero
# for e=2; for e=3 it is <=4 per exterior heavy, all of height 3.
for a,h in ((7,5),(8,5),(8,6)):
    e=a-h; base=C(a-1,4)-C(h,4)
    for T in map(mask,[(1,2,3,4),(1,2,3,8),(2,3,4,5,8)]):
        rs=[r for r in R if sub(r,T)]
        pairs=[p for p in F if rk(p)==2 and sub(p,T)]
        # Cache disallowed pairs of exterior heights, using c<=e for exterior meets.
        def pair_cap(J,K):
            meet=J&K
            return a+(0 if rk(meet)<3 else h if sub(meet,T) else e)
        through=[[j for j,p in enumerate(pairs) if sub(p,r)] for r in rs]
        for heavy in ((False,True) if e==3 else (None,)):
            ext_bound=(4*(1 if heavy else 2)) if e==3 else 0
            target=base+1-ext_bound
            opts=[]
            for r in rs:
                row=[(0,0,{},0)]
                for c in range(1,(2 if heavy is False else h)+1):
                    initial=(e-1)*C(c,3)
                    floors={J:c for J in star[r] if J!=T}
                    if initial:row.append((initial,c,floors,0))
                    for d in range(2,min(e,h-c)+1):
                        bonus=C(d,2)*C(c,2)+C(d,3)*c
                        if bonus:
                            for J in floors:row.append((initial+bonus,c,{**floors,J:c+d},J))
                opts.append(row)
            # Ignore dormant flats and unnecessary exterior increments. All
            # omitted demands are nonnegative, so this is a relaxation.
            maxscore=[{cap:max(x[0] for x in row if x[1]<=cap) for cap in range(h+1)} for row in opts]
            ct=Counter(); example=[];start=monotonic()
            def dfs(i,sc,mx,puse,b):
                caps=[min([h-mx]+[h-puse[j] for j in through[k]]) for k in range(i,len(rs))]
                if sc+sum(maxscore[k][u] for k,u in enumerate(caps,i))<target:return
                if i==len(rs):
                    if heavy is True and mx<3:return
                    ct['residual']+=1
                    if not example:example.append((sc,b.copy()))
                    return
                for score,c,ds,J in opts[i]:
                    if c>caps[0]:continue
                    if any(v+w>pair_cap(K,L) for K,v in ds.items() for L,w in b.items()):continue
                    for j in through[i]:puse[j]+=c
                    dfs(i+1,sc+score,max(mx,c),puse,{**b,**ds})
                    for j in through[i]:puse[j]-=c
            dfs(0,0,0,[0]*len(pairs),{})
            print("a,h,T,internal-heavy",a,h,lab(T),heavy,
                  "internal cost needed",target,"residuals",ct["residual"],
                  "example",example[:1],"sec",round(monotonic()-start,2),flush=True)
```
