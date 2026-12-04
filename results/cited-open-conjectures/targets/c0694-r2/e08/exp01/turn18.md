```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import factorial as fac, prod, gcd
from fractions import Fraction
from time import monotonic
import sympy as sp

# Eliminate fifth-marker counts from an integer rounding inequality WITHOUT
# assuming that the counts are close to proportional. For a fifth row q,
# let a_B be its integer coefficient, X_O a four-marker count, m_B the
# number of roles of B in O, and r_p the RHS after subtracting the pins.
# For any modulus d, multiplier k and parent offsets c_O, necessity is:
# sum_p [k*r_p - sum_O c_O*X_O]_d <=
#      sum_{O,B} m_B*X_O*[k*a_B-c_O]_d .
# This follows by reducing each marker row modulo d, then using partition,
# nonnegativity, and the twelve-marker double count. The inequality is
# valid with X free. Test it on the known full proportional four-marker
# lift, for ALL compatible six-edge assignments, not just a matching.
I=bytes(range(16)); T=list(combinations(I,2))
P=list(permutations(range(4))); W=[(0,)+s for s in permutations((1,2,3))]
def parts(n,lo=1):
    if not n:yield ()
    for k in range(lo,n+1):
        for s in parts(n-k,k):yield (k,)+s
def cen(s):return prod(k**a*fac(a) for k,a in Counter(s).items())
def representative(s):
    a=bytearray(I);j=0
    for d in s:
        for i in range(j,j+d-1):a[i]=i+1
        a[j+d-1]=j;j+=d
    return bytes(a)
@lru_cache(None)
def shape(g):
    seen=set();s=[]
    for i in I:
        if i in seen:continue
        j=i;d=0
        while j not in seen:seen.add(j);j=g[j];d+=1
        s.append(d)
    return tuple(sorted(s))
def sw(g,i,j):
    a=bytearray(g);a[i],a[j]=a[j],a[i];return bytes(a)
even=[s for s in parts(16) if not len(s)%2]
M=[];rhs=[]
for s in parts(16):
    if not len(s)%2:continue
    g=representative(s);c=Counter(shape(sw(g,i,j)) for i,j in T)
    M.append([c[t] for t in even]);rhs.append(1)
for ds,count in [((4,4),343980),((7,),68640),((2,)*8,1365),((3,3),7280),((5,),0),
                 ((),1),((3,),0),((2,2),0)]:
    s=(1,)*(16-sum(ds))+ds
    M.append([int(t==s) for t in even]);rhs.append(sp.Rational(count*cen(s),fac(16)))
v,=sp.linsolve((sp.Matrix(M),sp.Matrix(rhs)))
f={s:Fraction(int(vv.p),int(vv.q)) for s,vv in zip(even,v)}
def canon(g,m):
    a=bytearray(I);seen=(1<<m)-1;k=m
    for i in range(m):
        j,v=i,g[i]
        while v>=m:
            seen|=1<<v;a[j]=k;j,k,v=k,k+1,g[v]
        a[j]=v
    ds=[]
    for i in range(m,16):
        if seen>>i&1 or g[i]==i:continue
        j,d=i,0
        while not (seen>>j&1):
            seen|=1<<j;j,d=g[j],d+1
        ds.append(d)
    for d in sorted(ds):
        for j in range(k,k+d-1):a[j]=j+1
        a[k+d-1]=k;k+=d
    return bytes(a)
@lru_cache(None)
def sz(g,m):
    seen=set();ds=[]
    for i in I:
        if i in seen:continue
        j,d,b=i,0,False
        while j not in seen:seen.add(j);b|=j<m;j,d=g[j],d+1
        if not b:ds.append(d)
    return fac(16-m)//cen(ds)
def gaps(k,m):
    if m==1:yield (k,)
    else:
        for d in range(k+1):
            for r in gaps(k-d,m-1):yield (d,)+r
def odd5(cap):
    sig=[[],[]]
    for s in permutations(range(5)):
        sig[sum(i>j for i,j in combinations(s,2))&1].append(s)
    for k in range(12):
        for r in range(k+1):
            for ds in parts(k-r,2):
                v=fac(11)//(fac(11-k)*cen(ds))
                if v>cap:continue
                for gs in gaps(r,5):
                    for s in sig[(1-k+len(ds))&1]:
                        a=bytearray(I);j=5
                        for i,d in enumerate(gs):
                            x=i
                            for _ in range(d):a[x]=j;x,j=j,j+1
                            a[x]=s[i]
                        for d in ds:
                            for l in range(j,j+d-1):a[l]=l+1
                            a[j+d-1]=j;j+=d
                        yield bytes(a)
@lru_cache(None)
def fiber(o):
    r=Counter()
    for p in range(4,16):
        a=bytearray(o);a[4],a[p]=a[p],a[4]
        a=bytes(p if j==4 else 4 if j==p else j for j in a)
        r[canon(a,5)]+=1
    return r
def nb(q):
    c=Counter(canon(sw(q,i,j),5) for i,j in T);r={}
    for b,a in c.items():
        w,t=divmod(sz(q,5)*a,sz(b,5));assert not t
        r[b]=w
    return r
def cyc(*ww):
    a=bytearray(I)
    for w in ww:
        for i,j in zip(w,w[1:]+w[:1]):a[i]=j
    return bytes(a)
pin={canon(cyc(w,(4,5)),4):i for i,w in enumerate(W)}
def ext(z,i):
    v=z+(0,0);seen=set()
    for j,k in combinations(range(len(v)),2):
        a,b=sorted((v[j],v[k]))
        if a&b or (a,b) in seen:continue
        seen.add((a,b));s=list(v);s[j]|=1<<i;s[k]|=1<<i
        yield tuple(sorted(x for x in s if x))
Z={()}
for i in range(6):Z={w for z in Z for w in ext(z,i)}
Z=sorted(Z)
assert len(Z)==12055
def act(g,p):
    pp=bytes(p)+I[4:];a=bytearray(I)
    for i,j in enumerate(g):a[pp[i]]=pp[j]
    return canon(a,5)
rm=[]
for p in P:
    s=[]
    for w in W:
        u=tuple(p[i] for i in w);j=u.index(0);s.append(W.index(u[j:]+u[:j]))
    rm.append([sum(1<<s[i] for i in range(6) if m>>i&1) for m in range(64)])
@lru_cache(None)
def signatures(delta):
    vals=[sum(delta[i] for i in range(6) if m>>i&1) for m in range(64)]
    out=defaultdict(list)
    for i,z in enumerate(Z):
        out[tuple(sorted([0]*(12-len(z))+[vals[m] for m in z]))].append(i)
    return out

@lru_cache(maxsize=30000)
def envelope(groups,k,d):
    # DP for minimum RHS at each possible offset residue. Costs >=12(d-1)
    # cannot violate any inequality. It suffices to try offsets among the
    # coefficient residues: raising an offset to the next observed residue
    # lowers cost by 12*X per unit, at least as fast as it lowers the LHS.
    cutoff=12*(d-1)
    dp={0:0}
    for x,am in groups:
        options={}
        for c in {(k*a)%d for a,m in am}:
            cost=x*sum(m*((k*a-c)%d) for a,m in am);s=c*x%d
            if cost<cutoff:options[s]=min(options.get(s,cutoff),cost)
        if not options:return ()
        nxt={}
        for j,h in dp.items():
            for s,z in options.items():
                t=(j+s)%d
                if h+z<min(nxt.get(t,cutoff),cutoff):nxt[t]=h+z
        if not nxt:return ()
        dp=nxt
    return tuple(sorted(dp.items()))

Q=set(odd5(2000));total=len(Q);reps=[]
while Q:
    q=min(Q);z={act(q,p) for p in P};Q-=z
    reps.append((q,len(z)))
assert sum(m for _,m in reps)==total==3900
print("cap 2000 fifth rows:",total,"S4 orbit reps:",len(reps),flush=True)
expired=set();certs=[];stats=Counter();seen_sig=set()
mods=list(range(2,25))+[27,29,31,32,37,41,43,47,53,55,59,61]
st=monotonic()
for q,orbitn in reps:
    row=nb(q);oo=sorted({canon(b,4) for b in row})
    r=sz(q,5);delta=[0]*6;groups=[]
    for o in oo:
        v=f[shape(o)]*sz(o,4);assert v.denominator==1;x=int(v)
        if not x:continue
        fib=fiber(o);am=Counter()
        for b,m in fib.items():am[row.get(b,0)]+=m
        if o in pin:
            a0=next(row.get(b,0) for b in fib if b[4]==4)
            a1=next(row.get(b,0) for b in fib if b[4]!=4)
            assert x==1
            r-=a0;delta[pin[o]]=a1-a0
        elif len(am)==1:r-=x*next(iter(am))
        else:groups.append((x,tuple(sorted(am.items()))))
    groups=tuple(sorted(groups,reverse=True));D=tuple(delta)
    sg=signatures(D);seen_sig.add(D)
    sigs=list(sg)
    assert all(12*r-sum(z)==sum(x*sum(a*m for a,m in am) for x,am in groups) for z in sigs)
    for d in mods:
        for k in range(1,d):
            if gcd(k,d)!=1:continue
            stats["row-multiplier tests"]+=1
            env=envelope(groups,k,d)
            if not env:continue
            stats["nontrivial envelopes"]+=1
            for z in sigs:
                bad=next(((c,bnd,sum((k*(r-v)-c)%d for v in z)) for c,bnd in env
                          if sum((k*(r-v)-c)%d for v in z)>bnd),None)
                if bad is None:continue
                stats["violated signature tests"]+=1
                ids=sg[z];expired.update(ids)
                if len(certs)<8:
                    certs.append((q.hex(),r,D,d,k,bad,Z[ids[0]],len(ids)))
                sigs.remove(z)
                # Revisit remaining signatures for this same inequality below.
                for z1 in list(sigs):
                    if any(sum((k*(r-v)-c)%d for v in z1)>bnd for c,bnd in env):
                        expired.update(sg[z1]);sigs.remove(z1)
                break
            if not sigs:break
        if not sigs:break
    if len(expired)==len(Z):break
# Testing representatives is sufficient iff a skeleton is rejected when
# ANY marked relabeling violates a representative row.
gone={Z[j] for j in expired}
while expired:
    j=expired.pop();z=Z[j]
    gone.update(tuple(sorted(a[m] for m in z)) for a in rm)
orb=set()
for z in Z:
    if z in gone:continue
    orb.add(min(tuple(sorted(a[m] for m in z)) for a in rm))
print("moduli:",mods,"stats",dict(stats),"pin coefficient patterns",len(seen_sig),
      "elapsed",round(monotonic()-st,2),flush=True)
print("fixed-four-lift eliminated outside-labeled skeletons",len(gone),"/12055;",
      "surviving S4xS12 orbits",len(orb),"/606",flush=True)
for c in certs:print("violated row hex, residual, edge weights, d,k,(offset,RHS,LHS), vertex masks, multiplicity:",c)
```
