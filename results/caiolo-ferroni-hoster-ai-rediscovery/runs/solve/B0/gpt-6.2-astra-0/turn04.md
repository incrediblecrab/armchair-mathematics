```python
import numpy as np, itertools, math, time, random
# A rank-r tower of cones. Encode each maximal chain by the permutation
# of the insertion steps, weighting insertion i by q_i^(position-1).
# Relative to the increasing permutation on step indices its normalized
# weight is prod(t_i^(# smaller indices following i)), t_i=1/q_i.
def pre(r):
    opts=[]
    for n in range(1,r):
        b=np.arange(1<<max(0,n-1),dtype=np.int32); rows=[]
        for j in range(n+1):
            # insert n+1 after j letters; comparison with previous is increasing,
            # with next decreasing; discard old comparison at j.
            lo=(1<<max(0,j-1))-1
            keepfrom=(1<<j)-1
            ix=(b&lo)|((b&~keepfrom)<<1)|((1<<j) if j<n else 0)
            rows.append(ix)
        opts.append(np.concatenate(rows))
    by=np.array([(s.bit_count() if not((s&(s<<1)) or (s&(1<<(r-2)))) else r) for s in range(1<<(r-1))])
    return opts,by
def test(r,v,opts,by):
    a=np.ones(1)
    for n,t in enumerate(v,1):
        a=np.bincount(opts[n-1],weights=(np.power(t,np.arange(n,-1,-1))[:,None]*a).ravel(),minlength=1<<n)
    g=np.bincount(by,weights=a)[:(r-1)//2+1]
    z=np.roots((g*np.exp(np.arange(len(g))*-math.log(g[-1])/(len(g)-1)))[::-1])
    if max(abs(z.imag)/abs(z))>1.e-6:return -1
    z.sort();return min(z[:-1]/z[1:]-1)
rng=random.Random(44);start=time.monotonic();best=1e15
for it in range(14000):
    r=rng.choice([5,6,7,8,9,10,11,12,13,14,15])
    if it==0: mem={}
    if r not in mem:mem[r]=pre(r)
    qs=[rng.choice([1,1,1,2,3,7,17,257,65537,2**30]) for _ in range(r-1)]
    v=[1/q for q in qs]
    val=test(r,v,*mem[r])
    if val<best:best,rec=val,qs
    if val<0 or time.monotonic()-start>75:break
print(it+1,best,rec)
```
