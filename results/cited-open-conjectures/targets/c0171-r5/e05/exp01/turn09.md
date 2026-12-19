```python
from collections import Counter

# Can the final certificate use only coarse packing or a coarser attachment
# cost? Use twice the radius upper bound, without rounding it down.
def packing(N,D,L,B,q):
    # ( (N-L)/sqrt(D) + L*sqrt(L/B) )^2 < 4*q
    a=N-L
    e=4*q*D*B-a*a*B-D*L**3
    return e>0 and e*e>4*a*a*B*D*L**3

def edge(N,D,u,s,q,mode):
    # Necessary strict index test a*sqrt(3)+b < c*sqrt(D).
    if mode=="full":
        a,b,c=2*(D*N-u),2*u*(D+3),(q-s)*(D+3)
    elif mode=="two thirds":
        a,b,c=6*D*N,4*u*(D+3),3*(q-s)*(D+3)
    else:
        a,b,c=2*D*N,0,(q-s)*(D+3)
    e=D*c*c-3*a*a-b*b
    return c>0 and e>0 and e*e>12*a*a*b*b

counts=Counter()
last={}
for L in range(2,45):
    for N in range(max(3,L),8*L):
        for D in range(3,min(N,N-L+3)+1):
            for u in (1,2,3):
                for s in (0,1):
                    q=min(2*L,N-D+2+s+u)
                    if N*N>=4*q*D: continue
                    passes=(True,packing(N,D,L,5*N,q),
                            packing(N,D,L,5*N-2*L,q))
                    for mode in ("full","two thirds","no leaf credit"):
                        if not edge(N,D,u,s,q,mode): continue
                        for i,p in enumerate(passes):
                            if p:
                                counts[mode,i]+=1
                                last[mode,i]=(N,D,L,u,s,q)
for mode in ("full","two thirds","no leaf credit"):
    print(mode,[(name,counts[mode,i],last.get((mode,i))) for i,name in
                enumerate(("global only","B=5N","B=5N-2L"))])
```
