```python
from dual_research import *
import time

def coalesced_flags(q,a,b,t,N):
    # Truncate PG(a+b-1,q) direct_sum U_{N,N} to rank a+t.
    # Coalesce blocks consisting of an a-dimensional graph and t auxiliary points.
    r=a+t
    @lru_cache(None)
    def alpha(d,n,S):
        if not S:
            return 1
        s=S.bit_length()
        return sum(
            gaussian(d,i,q)*comb(n,s-i)*alpha(i,s-i,S^(1<<(s-1)))
            for i in range(max(0,s-n),min(d,s)+1)
        )
    blocks=q**(b*(a-1))*comb(N,t)
    top=1<<(r-2)
    return {
        S:alpha(a+b,N,S)+(
            blocks*(alpha(a,t,S^top)-alpha(a,t,S)) if S&top else 0
        )
        for S in range(1<<(r-1))
    }

start=time.time()
found=False
tested=0
for r in range(4,12):
    for a in range(2,min(6,r)):
        t=r-a
        for b in sorted(set((a,a+1,2*a))):
            for q in (2,5,37,257):
                maxN=q**b
                Ns=sorted(set((t,max(t,min(maxN,q)),max(t,maxN//2),maxN)))
                for N in Ns:
                    if N>maxN:
                        continue
                    F=coalesced_flags(q,a,b,t,N)
                    H=from_gamma(gamma_dual(F,r),r-1)
                    assert all(c>0 for c in H)
                    tested+=1
                    if test(H,("general coalescence",q,a,b,t,N)):
                        found=True
                        break
                if found:
                    break
            if found:
                break
        if found:
            break
    print("rank",r,"tested",tested,"elapsed",round(time.time()-start,2),flush=True)
    if found or time.time()-start>240:
        break
print("FOUND",found,"TOTAL",tested)
```
