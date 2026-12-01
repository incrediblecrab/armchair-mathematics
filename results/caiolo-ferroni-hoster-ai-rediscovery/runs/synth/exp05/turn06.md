```python
from array import array
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, factorial
from time import monotonic
import sympy as sp

start=monotonic()
E=65535
cols=[]
for p in range(16):
    a,b,c,d=[p>>j&1 for j in range(4)]
    cols.append(sum(v<<i for i,v in enumerate((1,a,b,c,d,a*b,a*c,a*d,b*c))))
seed=[0]*65536
def visit(i,m,piv):
    if i==16:
        seed[m]=len(piv)
        return
    visit(i+1,m,piv)
    v=cols[i]
    while v and v.bit_length() in piv: v^=piv[v.bit_length()]
    visit(i+1,m|1<<i,piv|{v.bit_length():v} if v else piv)
visit(0,0,{})
rank=[m.bit_count()+seed[E^m]-9 for m in range(65536)]
F=sorted((m for m in range(65536) if all(rank[m|1<<j]>rank[m] for j in range(16)
          if not m>>j&1)),key=lambda m:(rank[m],m))
below={m:tuple(t for t in F if t!=m and t&m==t) for m in F}

def table(perm):
    return tuple(tuple(sum(1<<perm[j+i] for i in range(4) if m>>i&1)
                       for m in range(16)) for j in (0,4,8,12))
def act(t,m):
    return t[0][m&15]|t[1][m>>4&15]|t[2][m>>8&15]|t[3][m>>12]
G=[]
for b,c,d in product(range(2,8),range(2,8),range(8,16)):
    if b//2==c//2: continue
    L=[sum(((p&v).bit_count()%2)<<j for j,v in enumerate((1,b,c,d))) for p in range(16)]
    for h in range(16):
        pi=[p^h for p in L]
        G.append((table(pi),table([pi.index(j) for j in range(16)])))
# For contraction by X the series multiplicities inside X matter only
# through the number ell of free dual elements. Canonicalize everything
# outside X under the unweighted seed group, caching all contractions.
maps={}
canon={}
geom={}
for X in F:
    if X in maps: continue
    stabilizer=[]
    for pi,inv in G:
        Y=act(pi,X)
        assert Y in below and rank[X]==rank[Y]
        maps[Y]=(X,inv)
        if X==Y: stabilizer.append(pi)
    C=E^X
    t=0
    ct=array('i',[-1])*65536
    while True:
        if ct[t]<0:
            for pi in stabilizer:
                ct[act(pi,t)]=t
        if t==C: break
        t=(t-C)&C
    canon[X]=ct
    upper=[Y for Y in F if Y&X==X]
    idx={Y:i for i,Y in enumerate(upper)}
    geom[X]=[(Y,rank[Y]-rank[X],Y.bit_count()-X.bit_count(),
              tuple(idx[Z] for Z in below[Y] if Z in idx),
              tuple(idx[Z] for Z in below[Y] if Z in idx and rank[Z]+1==rank[Y]))
             for Y in upper]
print("Seed automorphisms",len(G),"flat representatives",len(canon),
      "subset representatives",len(set(canon[0])),"seconds",round(monotonic()-start,2),flush=True)

N=32
nb=(factorial(N).bit_length()+N+8)//8+1
bits=8*nb
B=1<<bits
kb=(2*N+9)//8
K=1<<(8*kb)
pw=[(K+1)**i for i in range(N+1)]
binpol=[[pw[v-i]<<(8*kb*i) for i in range(v+1)] for v in range(N+1)]
def pack(c):
    return int.from_bytes(b''.join(v.to_bytes(nb,'little') for v in c),'little')
eu=[1]
boolean=[1]
for j in range(1,N+1):
    eu=[(i+1)*(eu[i] if i<len(eu) else 0)+(j-i)*(eu[i-1] if i else 0) for i in range(j)]
    boolean.append(pack(eu))

@lru_cache(None)
def solve(X,S):
    if X==E: return boolean
    base=[]
    raws=[]
    qs=[]
    sizes=[]
    kernels={}
    for Y,q,y,lo,cover in geom[X]:
        v=y+(S&Y).bit_count()
        bv=1 if not q else sum(base[j]*(v-sizes[j]) for j in cover)//q
        ind=[0]*(q+1)
        ind[q]=bv
        for j in lo: ind[qs[j]]+=base[j]
        raw=sum((-1)**i*z*binpol[v][i] for i,z in enumerate(ind))-sum(raws[j] for j in lo)
        base.append(bv)
        qs.append(q)
        sizes.append(v)
        raws.append(raw)
        Y0,trans=maps[Y]
        t=canon[Y0][act(trans,S&~Y)]
        assert t>=0
        key=(Y0,t,q,v)
        kernels[key]=kernels.get(key,0)+(-1)**q*raw
    mu=sum((-1)**(q-i)*z for i,z in enumerate(ind))
    vals=[]
    blocks=[(q,v,enc,vals if Y0==X else solve(Y0,t))
            for (Y0,t,q,v),enc in kernels.items() if enc]
    for ell in range(2*X.bit_count()+1):
        num=0
        for q,v,enc,tail in blocks:
            total=v+ell
            if total<q+2: continue
            bb=(enc*pw[ell]).to_bytes((total+1)*kb,'little')
            for t in range(q+2,total+1):
                a=int.from_bytes(bb[t*kb:(t+1)*kb],'little')
                if a:
                    z=a*tail[total-t]
                    num+=(z<<(bits*(t-q)))-(z<<bits)
        a,b=divmod(num,B-1)
        assert b==0
        vals.append(mu+a)
    return vals

def gamma(S):
    d=8+S.bit_count()
    bb=solve(0,S)[0].to_bytes((d+1)*nb,'little')
    c=[int.from_bytes(bb[i:i+nb],'little') for i in range(0,len(bb),nb)]
    assert c==c[::-1]
    g=[]
    for i in range(d//2+1):
        g.append(c[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    assert min(g)>0
    return tuple(g)

x=sp.Symbol("x")
def sturm(c):
    a=sp.Poly.from_list(c[::-1],x,domain=sp.ZZ).sqf_part()
    d=a.degree()
    seq=[a]
    b=a.diff()
    while b:
        seq.append(b)
        rem=a.prem(b if b.LC()>0 else -b)
        a,b=b,-rem.primitive()[1]
    def var(v):
        s=[p>0 for p in v if p]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (d,var([(-1)**p.degree()*p.LC() for p in seq]),var([p.TC() for p in seq]),
            var([p.LC() for p in seq]))

reps=sorted(set(canon[0]),key=lambda m:(m.bit_count(),m))
allg={}
for i,S in enumerate(reps):
    g=gamma(S)
    cert=sturm(g)
    k=len(g)-1
    if cert!=(k,k,0,0):
        print("CHECK",S,"gamma",g,"Sturm",cert,flush=True)
    allg[S]=g
    if (i+1)%100==0: print("solved",i+1,"seconds",round(monotonic()-start,2),flush=True)
tri=sum(1<<p for p in (0,4,8))
assert allg[canon[0][tri]]==(2772,4944453,342204286,3895571461,9485249776,3875636387)
sw=table([(p&5)|((p&2)<<2)|((p&8)>>2) for p in range(16)])
ds=defaultdict(set)
cls=Counter()
mix=None
for S in range(65536):
    g=allg[canon[0][S]]
    h=allg[canon[0][act(sw,S)]]
    ds[S.bit_count()].add(g)
    delta=[a-b for a,b in zip(h,g)]
    cls["equal" if not any(delta) else "up" if min(delta)>=0 else "down" if max(delta)<=0 else "mixed"]+=1
    if min(delta)<0<max(delta) and mix is None: mix=(S,g,h)
print("All binary capacities 1/2: number of orbit representatives",len(reps),
      "distinct H* by number of doubles",[len(ds[n]) for n in range(17)],
      "switch comparisons",dict(cls),"mixed example",mix,flush=True)

# Common rational signs for every gamma of each fixed degree of H*.
for n in range(17):
    d=8+n
    k=d//2
    P=list(ds[n])
    for step in (64,32,16,8,4,2,1):
        prev=1
        nc=0
        for j in range(-64*(d+8),64*(12+2*d.bit_length())+1,step):
            e,f=divmod(j,64)
            a=round(2**(f/64)*65536)
            b=16-e
            if b<0: a,b=a<<-b,0
            sig=0
            for g in P:
                z=g[-1]
                for i,t in enumerate(reversed(g[:-1]),1):
                    z=(t<<(b*i))-a*z
                sg=(z>0)-(z<0)
                if not sg or (sig and sg!=sig): break
                sig=sg
            else:
                if sig!=prev: nc+=1; prev=sig
        nc+=prev!=(-1)**k
        if nc==k: break
    print("doubles",n,"degree H*",d,"common gamma sign changes",nc,"of",k,
          "subdivisions/octave",64//step,flush=True)
print("Contraction cache",solve.cache_info(),"seconds",round(monotonic()-start,2))
```
