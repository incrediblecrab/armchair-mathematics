```python
from math import gcd, prod
from time import monotonic
from collections import Counter

# Look past a flat stretch without storing its frontier: meet the two
# halves of an endpoint block in the exact quotient by the deeper HNF.
def red(x,B,start=0):
    x=list(x)
    for i in range(start,4):
        p=B[i]
        if p is not None and x[i]:
            q=x[i]//p[i]
            if q:
                for j in range(i,4):
                    x[j]-=q*p[j]
    return tuple(x)

def add(B,x):
    x=red(x,B)
    if not any(x): return B
    B=list(B)
    for i in range(4):
        b=x[i]
        if not b: continue
        p=B[i]
        if p is None:
            B[i]=x if b>0 else tuple(-z for z in x)
            break
        a=p[i]; g=gcd(a,b)
        if g==a:
            x=tuple(t-(b//a)*s for t,s in zip(x,p))
        else:
            v=pow(b//g,-1,a//g); u=(g-v*b)//a
            B[i]=tuple(u*s+v*t for s,t in zip(p,x))
            x=tuple((a//g)*t-(b//g)*s for s,t in zip(p,x))
    for i in reversed(range(4)):
        if B[i] is not None: B[i]=red(B[i],B,i+1)
    return tuple(B)

def prep(n):
    N=n-1; L=(n+1)//2
    V=[]; c=1; prev=0
    for k in range(n):
        s=1-2*(k&1)
        V.append((s*(prev+c),s*c,s*k*c,s*k*k*c))
        prev,c=c,c*(N-k)//(k+1)
    g=0; B=(None,)*4
    H=[None]*(L+1); H[L]=(g,B)
    for i in reversed(range(L)):
        h=N-i
        pair=(V[i],) if i==h else (V[i],V[h])
        ng=gcd(g,*(x for v in pair for x in v))
        if g and g!=ng:
            B=tuple(None if p is None else tuple(x*(g//ng) for x in p) for p in B)
        g=ng
        for v in pair: B=add(B,tuple(x//g for x in v))
        H[i]=(g,B)
    return V,H

def residue_rows(V,H,a,b):
    # All block columns are multiples of ga. In these units, membership
    # is equivalent to adj(B)*s == 0 mod (gb/ga)*det(B), coordinatewise.
    n=len(V); ga=H[a][0]; gb,B=H[b]
    assert all(p is not None for p in B)
    D=prod(B[i][i] for i in range(4)); M=D*(gb//ga)
    C=[]
    for i in range(4):
        C.append(tuple(((D if i==j else 0)-sum(B[h][i]*C[h][j] for h in range(i)))//B[i][i]
                       for j in range(4)))
    vs=[tuple(t//ga for t in V[k]) for i in range(a,b) for k in (i,n-1-i)]
    R=[]
    for row in C:
        v=[sum(x*y for x,y in zip(row,w))%M for w in vs]
        g=gcd(M,*v)
        if g!=M: R.append((M//g,[x//g for x in v]))
    return R

def keys(R,begin,end,negative):
    K=[0]*(1<<(end-begin))
    for M,vs in R:
        s=[0]
        for x in vs[begin:end]:
            if negative and x: x=M-x
            if x:
                d=M-x
                s += [z+x if z<d else z-d for z in s]
            else:
                s+=s
        shift=(M-1).bit_length()
        K=[(h<<shift)|z for h,z in zip(K,s)]
    return K

def survivors(V,H,a,b):
    R=residue_rows(V,H,a,b)
    t=b-a; split=2*(t//2)
    right=keys(R,split,2*t,False)
    rightset=set(right)
    live=0
    for mask,key in enumerate(right):
        if mask and not key:
            live |= 1<<((split+(mask&-mask).bit_length()-1)//2)
    for mask,key in enumerate(keys(R,0,split,True)):
        if mask and key in rightset:
            live |= 1<<(((mask&-mask).bit_length()-1)//2)
    return live

# Direct check includes positive and negative quotient matches, without
# using the adjugate or the meet-in-the-middle implementation.
checked=positive=negative=0
for n in (17,24,39,66):
    V,H=prep(n)
    for b in range(2,len(H)-1):
        g,B=H[b]
        if None in B: continue
        a=max(0,b-4)
        vs=[V[k] for i in range(a,b) for k in (i,n-1-i)]
        sums=[(0,0,0,0)]
        for v in vs: sums += [tuple(x+y for x,y in zip(s,v)) for s in sums]
        true=0
        for mask,s in enumerate(sums[1:],1):
            if all(x%g==0 for x in s) and not any(red(tuple(x//g for x in s),B)):
                true |= 1<<(((mask&-mask).bit_length()-1)//2)
        assert survivors(V,H,a,b)==true,(n,a,b)
        checked+=1; positive+=true.bit_count(); negative+=b-a-true.bit_count()
print("block_oracle_checks",checked,"viable_root_decisions",positive,
      "excluded_root_decisions",negative,flush=True)

deadline=monotonic()+245
for n in (8193,8194,8200):
    if monotonic()+8>deadline: break
    tic=monotonic()
    V,H=prep(n); L=len(H)-1
    # Turn 3 independently exhausted all roots a >= n-4303.
    unresolved=(1<<(n-4303))-1
    jumps=[b for b in range(1,L) if H[b]!=H[b-1] and None not in H[b][1]]
    for W in (8,12,16,20):
        stats=Counter()
        for b in reversed(jumps):
            a=max(0,b-W)
            want=(unresolved>>a)&((1<<(b-a))-1)
            if not want: continue
            if monotonic()>=deadline: break
            # Trim already known outer roots from this query.
            z=(want&-want).bit_length()-1
            a+=z; want>>=z
            live=survivors(V,H,a,b)
            killed=want&~live
            unresolved &= ~(killed<<a)
            stats["blocks"]+=1; stats["new_exclusions"]+=killed.bit_count()
        deepest=unresolved.bit_length()-1
        print("n",n,"block_limit",W,"completed_pass",monotonic()<deadline,
              "block_queries",stats["blocks"],"new_exclusions",stats["new_exclusions"],
              "unresolved_first_nonzero_roots",unresolved.bit_count(),"of",L,
              "deepest_unresolved_root",deepest,
              "excluded_central_interval",(deepest+1,n-2-deepest),
              "seconds",round(monotonic()-tic,2),flush=True)
        if unresolved.bit_count()<=100:
            print("unresolved_roots",[i for i in range(L) if unresolved>>i&1],flush=True)
        if not unresolved or monotonic()>=deadline: break
    del V,H
```
