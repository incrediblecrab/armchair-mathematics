```python
from math import isqrt
from collections import Counter

# Audit which bounds are actually necessary. No imported rank/order/degree
# screens. Stages only relax the already tested scalar inequalities.
def packing(N,D,J,B,r):
    if not J: return N*N < 8*r*D
    a = N-J
    e = 8*r*D*B - a*a*B - J**3*D
    return e > 0 and e*e > 4*a*a*J**3*D*B

def edge_test(N,D,t,s,r):
    # 2(DN-t)sqrt(3) + 2t(D+3) < (2r-s)(D+3)sqrt(D)
    a,b,c = 2*(D*N-t),2*t*(D+3),(2*r-s)*(D+3)
    e = D*c*c-3*a*a-b*b
    return c>0 and e>0 and e*e>12*a*a*b*b

counts=Counter()
last={}
for L in range(2,45):
    for N in range(max(3,L),8*L):
        for D in range(3,min(N,N-L+3)+1):
            B=3*L+5*(N-L)
            if not packing(N,D,L,B,L): continue
            J=max(0,L-7)
            B1=3*J+5*(N-L-D+3)
            for s in (0,1):
                for t in range(1,min(N,isqrt(4*D-1))+1):
                    n=N+t+s
                    tree=(N+3-D+min(2,t)+s)//2
                    global_r=min(n-D,(n-max(0,t-2,D-2))//2)
                    for stage,r in enumerate((L,min(L,tree),min(L,tree,global_r),
                                              min(L,tree),min(L,tree),min(L,tree))):
                        if not edge_test(N,D,t,s,r): continue
                        if not packing(N,D,L,B,r): continue
                        if stage==3 and not packing(N,D,J,B1,r): continue
                        if stage==4 and (18*(t-s))**2 >= (14*(2-s))**2*D: continue
                        if stage==5 and not (packing(N,D,J,B1,r) and
                                            (18*(t-s))**2 < (14*(2-s))**2*D): continue
                        counts[stage]+=1
                        last[stage]=(N,D,L,t,s,r)
print("0=L only; 1=+tree; 2=+global; 3=tree+hub; 4=tree+leaf; 5=tree+hub+leaf")
print([(j,counts[j],last.get(j)) for j in range(6)])
```
