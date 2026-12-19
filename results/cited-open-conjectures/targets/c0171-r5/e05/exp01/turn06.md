```python
from math import isqrt
from collections import Counter

def pack(N,D,J,B,r):
    if J == 0:
        return N*N < 8*r*D
    a = N-J
    e = 8*r*D*B-a*a*B-J**3*D
    return e > 0 and e*e > 4*a*a*J**3*D*B

# Independent audit: drop ALL logged lower bounds on rank, h, Delta and N.
# Use the core edge inequality 1/sqrt(ij) >= sqrt(l*D)/(l+D)*(1/i+1/j)
# for l<=i,j<=D. Each support then contributes at least
# 1/sqrt(D)-sqrt(l*D)/((l+D)*D) beyond the core baseline, since
# x - sqrt(l*D)/(l+D)*x^2 is increasing for 0<=x<=1.
# A two-edge arm adds at least 1/2 more than a single leaf.
def ratio_pass(N,D,t,arm,r,l):
    a = 2*(D*N-t)
    b = 2*t*(l+D)
    c = (2*r-arm)*(l+D)
    e = D*c*c-l*a*a-b*b
    return e > 0 and e*e > 4*l*a*a*b*b

counts = Counter()
boxes = {2:[],3:[]}
for L in range(2,45):
    for N in range(max(3,L),8*L):
        for D in range(3,min(N,N-L+3)+1):
            J=max(0,L-7)
            B=min(J*D,3*J+5*(N-L-D+3))
            B0=min(L*D,3*L+5*(N-L))
            if not pack(N,D,L,B0,L) or not pack(N,D,J,B,L): continue
            for arm in (0,1):
                for t in range(1,min(N,isqrt(4*D-1))+1):
                    if (18*(t-arm))**2 >= (14*(2-arm))**2*D: continue
                    n=N+t+arm
                    r=min(L,n-D,(n-max(0,t-2,D-2))//2,
                          (N+3-D+min(2,t)+arm)//2)
                    if r<=0 or r*r<=n-1: continue
                    if not pack(N,D,L,B0,r) or not pack(N,D,J,B,r): continue
                    counts["before edge ratio"]+=1
                    for l in (2,3):
                        if ratio_pass(N,D,t,arm,r,l):
                            boxes[l].append((N,D,L,t,arm,r))
for l,s in boxes.items():
    print("minimum core total degree",l,":",len(s),"of",counts["before edge ratio"])
    if s:
        print("ranges (N,Delta,L,t,arm,r):",[(min(z),max(z)) for z in zip(*s)])
        print("counts by Delta:",sorted(Counter(x[1] for x in s).items()))
        print("largest N and largest h:",max(s),max(s,key=lambda x:x[0]+x[3]+x[4]-2*x[5]))
```
