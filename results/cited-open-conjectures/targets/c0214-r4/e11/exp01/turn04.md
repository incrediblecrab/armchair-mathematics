```python
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from operator import mul
from time import monotonic

# Stress-test a gap suggested by the width-42 leader: its third outer part
# is no larger than its first inner part. Open the gap strictly and vary
# the overlap k of the first two outer rows, without removing the shifted tail.
#
# lambda=(a+k,a+k-1,4,2,1), mu=(a,2), a>=5, k>=2.
# Write F_k for the untransformed full entry and H0 for the density of
# (a,4,2,1)/(2). The possible intermediate partitions are exactly
# (2,) and (a+k-1-r,4,2,1), 1<=r<k.
#
# E = summation through u, S = summation through u-1. They commute.
# The proposed identity F_k=-S E^(k-1) T^-1[H0] holds vertically at k=1.
# At (2,) the left prefix is binom(u+k-1,k-1); the right suffix is -F_k.
# At j=a+i, the left prefix is E^(k-1-i) F_(i+1), equal to F_k by
# induction. The right suffix is binom(u+r-1,r), r=k-1-i. Hockey-stick
# therefore gives exactly F_k, not merely equality at four sample points.
# Test the individual summands independently before using this acceleration.

pts = ((3,4),(7,8),(1,4),(1,8))

def family(a,k):
    return (a+k,a+k-1,4,2,1),(a,2)

def model(a,k):
    # H0 = x^(a-5) H_{(5,4,2,1)/(2)}. Multiply by x^(k-1)(1-x).
    return ((2,a+k-3,4),(2,a+k-2,4),(4,a+k-2,5))

def cells(L,a):
    return {(i,i+j) for i,l in enumerate(L)
            for j in range(a[i] if i<len(a) else 0,l)}

def contains(L,a):
    return len(a)<=len(L) and all(j<=i for i,j in zip(L,a))

def marked_connected(L,a):
    if not contains(L,a):
        return False
    C=cells(L,a)
    tip=(0,L[0]-1)
    if tip not in C:
        return False
    visit={tip}
    todo=[tip]
    for i,j in todo:
        for t in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
            if t in C and t not in visit:
                visit.add(t)
                todo.append(t)
    return visit==C

def corner(L,a):
    C=sorted(cells(L,a))
    loc={t:1<<i for i,t in enumerate(C)}
    tip=loc[0,L[0]-1]
    pred=[]; succ=[]; adj=[]
    for i,j in C:
        p=loc.get((i-1,j),0)|loc.get((i,j-1),0)
        s=loc.get((i+1,j),0)|loc.get((i,j+1),0)
        pred.append(p); succ.append(s); adj.append(p|s)

    @lru_cache(None)
    def go(mask):
        if mask==tip:
            return (1,)
        reached=todo=tip
        while todo:
            b=todo&-todo
            t=adj[b.bit_length()-1]&mask&~reached
            reached|=t
            todo=(todo^b)|t
        if reached!=mask:
            return ()
        out=[0]*mask.bit_count()
        for side,nb in enumerate((pred,succ)):
            eligible=0
            bits=mask^tip
            while bits:
                b=bits&-bits
                bits^=b
                if not nb[b.bit_length()-1]&mask:
                    eligible|=b
            s=eligible
            while s:
                sign=1 if s.bit_count()&1 else -1
                for j,v in enumerate(go(mask^s)):
                    if side==0:
                        out[j]+=sign*v
                        out[j+1]+=sign*v
                    else:
                        out[j+1]-=sign*v
                s=(s-1)&eligible
        while out and not out[-1]:
            out.pop()
        return tuple(out)
    return go((1<<len(C))-1)  # coefficients of (x-1)^j

def inverse_model(a,k,u):
    return sum(b*(-1)**h*comb(u+e,e+h) for b,e,h in model(a,k))

def newton_value(h,u):
    return sum(b*comb(u,j) for j,b in enumerate(h) if j<=u)

ncheck=0
for a,k in ((5,2),(6,4),(7,5),(11,3)):
    L,mu=family(a,k)
    w=L[0]
    D=sum(L)-sum(mu)-1
    full=corner(L,mu)
    assert all(newton_value(full,u)==inverse_model(a,k,u) for u in range(D+1))
    found=set()
    for mask in range(1<<(w-2)):
        c=tuple(i+1 for i in reversed(range(w-2)) if mask>>i&1)
        L1=(w-1,)+c
        L2=(w-1,)+L[2:]
        if not (marked_connected(L1,mu) and marked_connected(L2,c)):
            continue
        found.add(c)
        left,right=corner(L1,mu),corner(L2,c)
        # E acts by 1+(x-1); S acts by x-1.
        E=tuple(p+q for p,q in zip(left+(0,),(0,)+left))
        S=(0,)+right
        for u in range(D+1):
            f=inverse_model(a,k,u)
            if c==(2,):
                expected=comb(u+k-1,k-1)*f
            else:
                r=w-1-c[0]
                expected=-comb(u+r-1,r)*f
            assert -newton_value(E,u)*newton_value(S,u)==expected,(L,mu,c,u)
        ncheck+=1
    assert found=={(2,)}|{(w-1-r,4,2,1) for r in range(1,k)}
print("independent corner recurrence checked all",ncheck,
      "intermediate polynomials in four splits, and all four full densities",flush=True)

@lru_cache(None)
def kernel(D,p,q):
    # Coefficients of sum_{j=0}^D q^(D-j) (q-p)^j (1-z)^j.
    c=(q-p)**(D+1)
    v=[(q**(D+1)-c)//p]
    for i in range(1,D+1):
        n=(-1)**(i+1)*comb(D+1,i)*c-(q-p)*v[-1]
        z,rem=divmod(n,p)
        assert not rem
        v.append(z)
    return tuple(v)

def split(a,k):
    terms=model(a,k)
    D=max(e+h for _,e,h in terms)+k-1
    row=[inverse_model(a,k,u) for u in range(D+1)]
    weights=[[v*w for v,w in zip(row,kernel(D,p,q))] for p,q in pts]
    sums=[[] for _ in pts]
    for r in range(1,k):
        b=[comb(u+r-1,r) for u in range(D+1)]
        for t,V in enumerate(weights):
            sums[t].append(-sum(map(mul,V,b)))
    b=[comb(u+k-1,k-1) for u in range(D+1)]
    out=[]
    for (p,q),V,vec in zip(pts,weights,sums):
        vec.append(sum(map(mul,V,b)))
        exact=sum(b*p**e*(q-p)**h*q**(D-e-h) for b,e,h in terms)
        assert sum(vec)==exact
        norm=sum(map(abs,vec))
        out.append((Q(exact,norm),Q(exact,q**D),Q(norm,q**D),sum(v<0 for v in vec)))
    return out

def strict_chains(L,a):
    # Start with delta_mu. For each application of Z, grow the row
    # coordinates in top-to-bottom order, so each comparable pair is counted
    # exactly once. Subtract the input to apply Z-I instead.
    a=a+(0,)*(len(L)-len(a))
    states=[]
    def walk(i,v,last):
        if i==len(L):
            states.append(v)
            return
        for s in range(a[i],min(L[i],max(last-1,0))+1):
            walk(i+1,v+(s,),s)
    walk(0,(),L[0]+1)
    index={s:i for i,s in enumerate(states)}
    edges=[[] for _ in L]
    for j,s in enumerate(states):
        for i,v in enumerate(s):
            if v>a[i]:
                z=index.get(s[:i]+(v-1,)+s[i+1:])
                if z is not None:
                    edges[i].append((j,z))
    vec=[0]*len(states)
    vec[index[a]]=1
    chain=[]
    for _ in range(sum(L)-sum(a)):
        v=vec.copy()
        for side in edges:
            for j,z in side:
                v[j]+=v[z]
        vec=[t-s for t,s in zip(v,vec)]
        chain.append(vec[index[L]])
    return chain,len(states)

for a,k in ((5,2),(7,8),(15,12),(23,19)):
    L,mu=family(a,k)
    c,states=strict_chains(L,mu)
    slope=sum(Q((-1)**i*v,i+1) for i,v in enumerate(c))
    beta=sum(Q(b,(e+h+1)*comb(e+h,e)) for b,e,h in model(a,k))
    assert slope==beta
    print("strict-chain check",L,mu,"states",states,"degree",len(c),
          "c1",c[0],"c_n",c[-1],"slope",slope,flush=True)

start=monotonic()
best=[None]*4
scored=0
for a in (5,7,12,18,30,42,65):
    for k in (2,3,4,6,8,12,16,24,32,48,64,96,128):
        if a+k<15:
            continue
        rec=split(a,k)
        scored+=1
        for j,(r,H,A,neg) in enumerate(rec):
            item=(r,a,k,H,A,neg)
            if best[j] is None or item<best[j]:
                best[j]=item
        if a==18 and k in (4,8,16,32,64,128):
            print("fixed a=18, k=",k,"floor(log2(abs_sum/H))",
                  [(r.denominator//r.numerator).bit_length()-1 for r,_,_,_ in rec])
print("family members ranked",scored)
for pt,(r,a,k,H,A,n) in zip(pts,best):
    print("point",Q(*pt),"minimum ratio",r,"a,k",a,k,
          "negative terms",n,"of",k,"density",H)
```
