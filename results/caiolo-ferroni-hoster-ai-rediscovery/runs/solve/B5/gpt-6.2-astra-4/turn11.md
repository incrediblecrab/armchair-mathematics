```python
from math import comb,log
from functools import lru_cache
import random,time,numpy as np
rng=random.Random(4499)
# Infinite-field vector matroid: n_i generic vectors in each coordinate
# subspace with support S_i. Choose n_i >= dim S_i.
def solve(S,N,R):
    s=len(S); allj=(1<<s)-1
    union=[0]*(1<<s)
    for j in range(1,1<<s):
        v=j&-j;union[j]=union[j-v]|S[v.bit_length()-1]
    @lru_cache(None)
    def flats(J):
        out=[]
        I=J
        while True:
            W=union[I]; B=[i for i in range(s) if (J^I)>>i&1]
            if all(S[i]&~W for i in B):
                # For a flat with exactly I as saturated groups, partial
                # selections must remain independent after any one addition.
                caps=[(union[sum(1<<B[i] for i in range(len(B)) if t>>i&1)]&~W).bit_count()-1 for t in range(1<<len(B))]
                h=[0]*(union[J].bit_count()-W.bit_count()+1)
                def rec(i,tot,vals,wt):
                    if i==len(B):h[tot]+=wt;return
                    t=1<<i
                    for a in range(min(caps[t+j]-z for j,z in enumerate(vals))+1):
                        rec(i+1,tot+a,vals+[z+a for z in vals],wt*comb(N[B[i]],a))
                rec(0,0,[0],1)
                out.extend((I,j,w) for j,w in enumerate(h) if w)
            if I==0:break
            I=(I-1)&J
        return out
    @lru_cache(None)
    def hf(J,b,r):
        if not r:return (1,),(1,)
        f=[0]*(r+1);h=f.copy()
        for I,j,v in flats(J):
            for i in range(min(b,r-1-union[I].bit_count()-j)+1):
                k=union[I].bit_count()+j+i;s=(-1)**(r-k-1)*comb(b,i)*v
                for l,g in enumerate(hf(I,j+i,k)[1]):
                    h[l]-=s*g
                    for u in range(r-k+1):f[l+u]+=s*g
        h=[a+b for a,b in zip(h,f)]
        assert h[0]==0 and h[1:]==h[:0:-1]
        return tuple(h[1:]),tuple(f)
    h=hf(allj,0,R)[0];g=[]
    for i in range((R-1)//2+1):g.append(h[i]-sum(comb(R-1-2*j,i-j)*z for j,z in enumerate(g)))
    return h,g
start=time.time();best=(100,None);n=0
while time.time()-start<95 and n<17000:
    r=rng.randint(5,15);s=rng.randint(2,7)
    S=[sum(1<<x for x in rng.sample(range(r),rng.choice([2,3,rng.randint(2,r)]))) for i in range(s)]
    rr=0
    for v in S:rr|=v
    rank=rr.bit_count()
    if rank<5:continue
    R=rng.randint(max(5,rank-3),rank)
    N=[v.bit_count()+rng.choice([0,2,10,100,10**4,10**8,10**12]) for v in S]
    h,g=solve(S,N,R);n+=1
    a=np.array([log(x) for x in g]);a-=np.linspace(a[0],a[-1],len(a))
    z=np.sort(np.roots(np.exp(a[::-1])))
    score=min(abs(z[:-1]/z[1:]-1))
    if score<best[0]:best=score,(S,N,R)
    if max(abs(z.imag)/abs(z))>1.e-6:print("candidate",S,N,R,h,g);break
print(n,best)
```
