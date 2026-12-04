```python
from itertools import product
from collections import Counter

# A quartic regular edge fixes its marked columns. At an unmarked base
# address, paying 1 for each of the k<=4 address coordinates leaves a
# cubic exterior slice, independent of the regular bit. Turn 1 gives
# exterior caps (2,3). Test whether cubic (2,3) slices can pack >4.
# Such a slice needs m>=7 by 2q<=m+2, and m<=9 by influence.
# At least one derivative is regular: 7*(3/8)>12/5.
# Its mark has codimension 2, with k=2 or 3 relevant address bits.
def rows(k,D,V):
    A=range(1<<k)
    out={}
    for F in range(1<<(1<<k)):
        if F&D!=V: continue
        r=[]
        for a in A:
            cap=10
            for H in (F,F^D):
                h=H>>a&1
                used=(D>>a&1)+sum(h^(H>>(a^(1<<i))&1) for i in range(k))
                cap=min(cap,2+h-used)
            r.append(cap)
        if min(r)>=0: out[F]=tuple(r)
    return out

for k,t in [(2,0),(3,2),(3,3)]:
    A=range(1<<k)
    other=(1<<t)-1
    D=1 if t==0 else 1|(1<<other)
    for V in ([0] if not t else [0,1<<other]):
        R=rows(k,D,V)
        # An exterior edge changes the i=0 row by a degree <=2 mask;
        # changes must respect residual capacities on both sides.
        adj={F:[G for G in R if G!=F and
                (k<3 or (G^F).bit_count()%2==0) and
                all(min(R[F][a],R[G][a])>0 for a in A if (G^F)>>a&1)]
             for F in R}
        todo=set(R); comps=[]
        while todo:
            S={todo.pop()}; stack=list(S)
            while stack:
                for G in adj[stack.pop()]:
                    if G not in S: S.add(G);todo.remove(G);stack.append(G)
            comps.append(S)
        print("cubic core",k,t,V,"rows",len(R),"components",Counter(map(len,comps)))
        for S in comps:
            if len(S)<=1: continue
            caps=[tuple(max((R[F][a] for F in S if (F>>a&1)==v),default=-1)
                        for v in (0,1)) for a in A]
            print("  variable column caps",Counter(caps[a] for a in A
                  if any(((F^next(iter(S)))>>a)&1 for F in S)))
```
