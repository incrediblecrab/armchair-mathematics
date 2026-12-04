```python
from math import isqrt
from collections import Counter

# W=sum_core C_v/k_v < 4, C_v the incident core-edge weight.
# M_v=max degree of a neighbor. Cauchy gives
# (sum_core 1/sqrt(M_v))^2 <= (2R)*W < 8r.
# Use BFS layers from a peripheral core vertex, L=D_core+1.
# One core vertex per selected layer is a representative.
# For J representatives with sum M_i <= B, all N vertices contribute
# at least (N-J)/sqrt(Delta) + J*sqrt(J/B).
def passes(N,D,J,B,r):
    if J==0:
        return N*N < 8*r*D
    assert B>0
    a=N-J
    e=8*r*D*B-a*a*B-J**3*D
    return e>0 and e*e>4*a*a*J**3*D*B

# Global certificate for the finite search: taking all L reps gives
# (N-L + L*sqrt(L/5))^2 < 8NL, since Delta<=N, sum M_i<=5N, r<=L.
# Thus sqrt(L/5)<1+sqrt(8*N/L)-N/L<=3, so L<=44. Also N<8L.
ans={}
counts=Counter()
for L in range(2,45):
    for N in range(max(24,L),8*L):
        for D in range(24,N-L+4):
            t=isqrt(4*D-1)
            n=N+t+1
            r=min(L,n-D,(n-max(41,D-2)+0)//2)
            if r*r<n: # n is an upper bound, not an actual order
                if r*r<N+1: continue
            if r<=0: continue
            for stage in range(3):
                if stage==0:
                    J=L
                    B=min(J*D,3*J+5*(N-L))
                elif stage==1:
                    # At least D vertices lie in the hub's three core layers.
                    # Discard up to seven layers within distance 2 of those.
                    J=max(0,L-7)
                    B=min(J*D,3*J+5*(N-L-D+3))
                else:
                    # Hong/Favaron bound with c>=107: R^2 >= m^2/(2m-n+1),
                    # increasing with both order and cycle rank.
                    nmin=N+1
                    mmin=nmin+106
                    if mmin*mmin>=r*r*(2*mmin-nmin+1): break
                    J=0; B=0
                if not passes(N,D,J,B,r): break
                counts[stage]+=1
                for name,val in [('N',N),('Delta',D),('L',L),('r',r)]:
                    key=(stage,name)
                    if key not in ans or val>ans[key][0]:
                        ans[key]=(val,(N,D,L,r,t))
print("feasible projected triples by cumulative stage:",dict(counts))
for key,val in sorted(ans.items()):
    print(key,val)
```
