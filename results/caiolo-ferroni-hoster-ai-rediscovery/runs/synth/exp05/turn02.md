```python
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")

def sturm(c):
    p = sp.Poly.from_list(c[::-1], x, domain=sp.ZZ)
    a = p.sqf_part()
    d = a.degree()
    b = a.diff()
    seq = [a]
    while b:
        seq.append(b)
        rem = a.prem(b if b.LC() > 0 else -b)
        a,b = b,-rem.primitive()[1]
    def var(vals):
        sig = [v > 0 for v in vals if v]
        return sum(a != b for a,b in zip(sig,sig[1:]))
    return (d, var([(-1)**q.degree()*q.LC() for q in seq]),
            var([q.TC() for q in seq]), var([q.LC() for q in seq]))

def gamma(c):
    d=len(c)-1
    g=[]
    for i in range(d//2+1):
        g.append(c[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g

def evaluation_rank(last):
    columns=[]
    for p in range(16):
        a,b,c,d=[p>>j&1 for j in range(4)]
        v=[1,a,b,c,d,a*b,a*c,a*d,b*c if last=="23" else c*d]
        columns.append(sum(x<<j for j,x in enumerate(v)))
    ranks=[0]*(1<<16)
    def visit(i,mask,basis):
        if i==16:
            ranks[mask]=len(basis)
            return
        visit(i+1, mask, basis)
        v=columns[i]
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        visit(i+1,mask|(1<<i),basis|{v.bit_length():v} if v else basis)
    visit(0,0,{})
    return ranks

def chow(w,rank):
    # Solve (x-1)T(u)=L(u;x)-x^k L(u;1/x), where T=(-1)^k H*,
    # L is the proper binomial sum of T and k is the complement nullity.
    dim=len(w)
    ns=[v+1 for v in w]
    size=prod(ns)
    N=sum(w)
    nb=(factorial(N).bit_length()+2*N+12)//8+1
    base=1<<(8*nb)
    half=base//2
    bias=[half]
    for _ in range(N):
        bias.append(bias[-1]*base+half)
    rk=np.asarray(rank,dtype=np.int16)
    masks=np.arange(len(rank))
    coloop=np.zeros(len(rank),dtype=np.int32)
    for j in range(dim):
        bit=1<<j
        coloop |= (rk[masks & ~bit]<rk)*bit
    ids=np.arange(size,dtype=np.int32)
    support=np.zeros(size,dtype=np.int32)
    single=support.copy()
    k=np.zeros(size,dtype=np.int16)
    stride=size
    for j,n in enumerate(ns):
        stride//=n
        t=ids//stride%n
        support |= (t!=0)*(1<<j)
        single |= (t==1)*(1<<j)
        k+=t.astype(np.int16)
    k-=rk[support]
    k[(coloop[support]&single)!=0]=-1
    k=k.tolist()
    # Precompute the small innermost box. Transform remaining axes by
    # divide-and-conquer, so memory is linear in the number of types.
    cut=dim
    tail=1
    while cut and tail*ns[cut-1]<=64:
        cut-=1
        tail*=ns[cut]
    from itertools import product
    ts=list(product(*(range(n) for n in ns[cut:])))
    lower=[[(j,prod(comb(a,b) for a,b in zip(u,v))) for j,v in enumerate(ts[:i])
            if all(a>=b for a,b in zip(u,v))] for i,u in enumerate(ts)]
    ans=[]
    def solve(ext,start,axis):
        if axis==cut:
            out=[]
            vals=[]
            for i,(ki,e,inds) in enumerate(zip(k[start:start+tail],ext.tolist(),lower)):
                lo=sum(vals[j] if mult==1 else mult*vals[j] for j,mult in inds)
                if ki<0:
                    t=0
                elif ki==0:
                    t=1
                else:
                    raw=(bias[ki]+e+lo).to_bytes((ki+1)*nb,'little')
                    h=0
                    sgn=(-1)**ki
                    first=[]
                    for b in range((ki+1)//2):
                        v=int.from_bytes(raw[(ki-b)*nb:(ki-b+1)*nb],'little')
                        v-=int.from_bytes(raw[b*nb:(b+1)*nb],'little')
                        h+=v
                        first.append(sgn*h)
                    co=first+first[:ki//2][::-1]
                    t=sgn*int.from_bytes(b''.join(v.to_bytes(nb,'little') for v in co),'little')
                    if start+i==size-1:
                        ans.extend(co)
                vals.append(t)
                out.append(lo+t)
            return np.array(out,dtype=object)
        n=ns[axis]
        step=len(ext)//n
        blocks=[]
        sums=[]
        for i in range(n):
            e=ext[i*step:(i+1)*step]
            if i:
                lo=blocks[0].copy()
                for j in range(1,i):
                    lo+=comb(i,j)*blocks[j]
                sums.append(lo)
                e=e+lo
            blocks.append(solve(e,start+i*step,axis+1))
        for i,lo in enumerate(sums,1):
            blocks[i]+=lo
        return np.concatenate(blocks)
    solve(np.zeros(size,dtype=object),0,0)
    assert len(ans)==N-rank[-1] and ans==ans[::-1]
    return ans

seed=evaluation_rank("23")
other=evaluation_rank("34")
def swap(p):
    return (p&5)|((p&2)<<2)|((p&8)>>2)
pm=[0]*65536
for m in range(1,65536):
    b=m&-m
    pm[m]=pm[m^b]|1<<swap(b.bit_length()-1)
assert all(seed[pm[m]]==other[m] for m in range(65536))
face=sum(1<<p for p in (3,7,11,15))
print("seed ranks, face ranks:",seed[-1],other[-1],seed[face],other[face],flush=True)
rank=[m.bit_count()+seed[65535^m]-seed[-1] for m in range(65536)]

# Affine symmetries of seed 23: fix y1 up to translation, act on
# (y2,y3) invertibly modulo y1, shear y4 by the first three coordinates.
linear=[]
for b in range(2,8):
    for c in range(2,8):
        if b//2==c//2: continue
        for d in range(8,16):
            linear.append(tuple(sum(((p&r).bit_count()%2)<<j for j,r in enumerate((1,b,c,d)))
                                for p in range(16)))
assert all(seed[sum(1<<perm[j] for j in (0,1,2,3))]==seed[15] for perm in linear)
todo=set(combinations_with_replacement(range(16),3))
rep={}
byrep={}
while todo:
    t=min(todo)
    orbit={tuple(sorted(perm[p]^v for p in t)) for perm in linear for v in range(16)}
    assert orbit<=todo
    for u in orbit: rep[u]=t
    todo-=orbit
    byrep[t]=len(orbit)
print("orbit sizes for three extra series elements:",byrep,flush=True)
results={}
for t,num in byrep.items():
    w=tuple(1+t.count(i) for i in range(16))
    c=chow(w,rank)
    cert=sturm(c)
    results[t]=c
    print("extra at",t,"orbit",num,"gamma",gamma(c),"Sturm(degS,V-,V0,V+)",cert,flush=True)
    if cert!=(11,11,0,0):
        print("CHECK",t,"H* ascending",c,flush=True)
for t in ((3,7,11),(0,3,7),(1,2,4)):
    a=rep[t]
    b=rep[tuple(sorted(swap(p) for p in t))]
    print("matched switch",t,"representatives",a,b,
          "gamma difference (34 minus 23)",[u-v for u,v in zip(gamma(results[b]),gamma(results[a]))])
```
