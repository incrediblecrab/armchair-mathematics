```python
from collections import defaultdict
from functools import lru_cache
from math import comb
from time import monotonic

# Direct Weyl recurrence, with a sorted alternant exponent tuple as the
# source lookup key. No factorization assumption or permutation cutoff.
def targets(r):
    cap = (1,) + (2,)*(r-2) + (1,)
    p = []
    def visit(a, b):
        if len(p) == r:
            if 2*b-a <= 1:
                yield tuple(p)
            return
        for c in range(max(0, 2*b-a-1), cap[len(p)]+1):
            p.append(c)
            yield from visit(b,c)
            p.pop()
    yield from visit(0,0)

@lru_cache(None)
def choices(i, step, reach, double):
    out = [((),0)]
    sites = [i+step*j for j in range(1,reach+1)]
    for j,x in enumerate(sites):
        out.append(((x,),1))
        if j < double:
            out.extend(((x,y),1+int(x!=y)) for y in sites[j:])
    return out

@lru_cache(None)
def binomial_weight(d,k):
    return tuple((d+2*j,(-1)**j*comb(k,j)) for j in range(k+1))

def divide(a,b):
    a = {e:c for e,c in a.items() if c}
    b = {e:c for e,c in b.items() if c}
    assert b
    if not a:
        return {}
    lo = min(a)-min(b)
    k = max(b)
    ans = {}
    for j in range(max(a)-k,lo-1,-1):
        v,rem = divmod(a.get(j+k,0),b[k])
        assert rem == 0
        if v:
            ans[j] = v
            for e,c in b.items():
                a[j+e] = a.get(j+e,0)-v*c
    assert not any(a.values())
    return ans

def run(r, deadline):
    start = monotonic()
    N = r+1
    rho = tuple(range(r,-1,-1))
    A = comb(N,3)
    order = sorted(targets(r),key=sum)
    cap = (1,)+(2,)*(r-2)+(1,)
    F = {}
    neg = zero = pos = gapped = reversed_step = 0
    nonid = 0
    for ix,p in enumerate(order):
        if ix%100 == 0 and monotonic()>deadline:
            print("time budget: stopping before completion of r =",r,flush=True)
            return False
        z = (0,)+p+(0,)
        delta = tuple(z[i]-z[i+1] for i in range(N))
        beta = tuple(2*x+d for x,d in zip(rho,delta))
        if ix==0:
            pol = {0:1}
        else:
            groups = defaultdict(int)
            for i,d in enumerate(delta):
                L = R = DL = DR = 0
                while L<i and p[i-1-L]:
                    if DL==L and p[i-1-L]==2:
                        DL += 1
                    L += 1
                while i+R<r and p[i+R]:
                    if DR==R and p[i+R]==2:
                        DR += 1
                    R += 1
                rc = choices(i,1,R,DR)
                for ll,l in choices(i,-1,L,DL):
                    a = list(beta)
                    for j in ll:
                        a[j] += 1
                    a[i] -= len(ll)
                    for rr,s in rc:
                        if not (ll or rr):
                            continue
                        for j in rr:
                            a[j] -= 1
                        a[i] += len(rr)
                        alpha = tuple(sorted(a,reverse=True))
                        if alpha in F:
                            perm_sign = 1
                            if any(x!=y for x,y in zip(a,alpha)):
                                nonid += 1
                                perm_sign = (-1)**sum(x<y for j,x in enumerate(a) for y in a[j+1:])
                            # (1-q^-2)^l (1-q^2)^s = (-1)^l q^(-2l) (1-q^2)^(l+s)
                            groups[alpha,d-2*l,l+s] += perm_sign*(-1)**l
                        a[i] -= len(rr)
                        for j in rr:
                            a[j] += 1
            rhs = defaultdict(int)
            for (alpha,d,k),v in groups.items():
                if v:
                    for e,c in binomial_weight(d,k):
                        v1 = v*c
                        for j,y in F[alpha].items():
                            rhs[e+j] += v1*y
            den = defaultdict(int,{0:N})
            for d in delta:
                den[d] -= 1
            pol = divide(rhs,den)
        F[beta] = pol
        assert all(abs(j)<=A and pol.get(-j)==c for j,c in pol.items())
        half = {j:c for j,c in pol.items() if j<=0}
        zero += A+1-len(half)
        pos += sum(c>0 for c in half.values())
        neg += sum(c<0 for c in half.values())
        if neg:
            j,c = next((j,c) for j,c in half.items() if c<0)
            print("NEGATIVE", "r",r,"h",1,"rho",rho,
                  "nu",tuple(x+d for x,d in zip(rho,delta)),"degree",A+j,"coeff",c,flush=True)
            return False
        if pol:
            gapped += int(len(pol)!=max(pol)-min(pol)+1)
            reversed_step += int(any(pol.get(j+1,0)<pol[j] for j in half if j<0))
        if p==cap:
            bottom = pol
    assert neg+zero+pos == len(order)*(A+1)
    if r==4:
        assert nonid==4 and [bottom[j] for j in range(-4,1)]==[1,11,51,121,160]
    if r==9:
        assert (len(order),nonid,pos,bottom[0])==(325,3900,2377,8311308090)
    print("r",r,"targets",len(order),"nonidentity paths",nonid,
          "half (-,0,+)",(neg,zero,pos),"gapped",gapped,"falling before midpoint",reversed_step,
          "bottom support",(A+min(bottom),A+max(bottom)),
          "edge",bottom[min(bottom)],"mid",bottom[0],
          "seconds",round(monotonic()-start,2),flush=True)
    return True

deadline = monotonic()+265
for r in (4,9,*range(10,18)):
    if not run(r,deadline):
        break
```
