```python
from math import comb, factorial, gcd, isqrt
from itertools import permutations
from collections import Counter
from functools import reduce
from time import monotonic
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Inventory the order-8 orbits exactly, without assuming an order-8 atlas.
# A rooted graph is a 7-graph plus a neighbor mask modulo its automorphisms.
# Minimizing the rooted code over all eight choices of root forgets the root.
def edges(m):
    return [(i,j) for j in range(m) for i in range(j)]
def eid(i,j):
    a,b = sorted((i,j))
    return b*(b-1)//2+a

def inventories():
    gs = [g for g in nx.graph_atlas_g() if len(g)==7]
    parent = np.array([sum(1<<eid(i,j) for i,j in g.edges()) for g in gs],
                      dtype=np.int32)
    perms = np.array(list(permutations(range(7))),dtype=np.int32)
    pe = np.array([[1<<eid(p[i],p[j]) for i,j in edges(7)] for p in perms],
                  dtype=np.int32)
    inv = np.argsort(perms,axis=1)
    back = np.zeros((len(perms),128),dtype=np.uint8)
    for s in range(1,128):
        b = s & -s
        back[:,s] = back[:,s-b] | (1 << inv[:,b.bit_length()-1])
    ci = np.full(1<<21,-1,dtype=np.int16)
    pi = np.zeros(1<<21,dtype=np.int16)
    seq = np.arange(len(perms),dtype=np.int16)
    stars = np.zeros((len(gs),128),dtype=np.uint8)
    sz = np.zeros(len(gs),dtype=np.int32)
    for g,M in enumerate(parent):
        ix = [i for i in range(21) if (M>>i)&1]
        images = np.bitwise_or.reduce(pe[:,ix],axis=1,initial=0)
        aut = np.flatnonzero(images==M)
        sz[g] = 5040//len(aut)
        ci[images],pi[images] = g,seq
        stars[g] = back[aut].min(axis=0)
    assert np.all(ci>=0) and sum(map(int,sz))==1<<21
    H = ((np.arange(128,dtype=np.int32)[None,:]<<21) | parent[:,None]).ravel()
    key = np.full(len(H),2**30,dtype=np.int32)
    for r in range(8):
        def swap(i):
            return 7 if i==r else r if i==7 else i
        M = np.zeros_like(H)
        for t,(i,j) in enumerate(edges(8)):
            M |= ((H>>t)&1)<<eid(swap(i),swap(j))
        lo,hi = M & ((1<<21)-1),M>>21
        g = ci[lo].astype(np.int32)
        key = np.minimum(key,128*g + stars[g,back[pi[lo],hi]])
    keys,idx = np.unique(key,return_inverse=True)
    sizes = np.zeros(len(keys),dtype=np.int64)
    np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    assert np.all(40320%sizes==0)
    ans = {}
    for m,rows in [(7,zip(parent,sz)),
                   (8,zip(parent[keys//128] | ((keys%128)<<21),sizes))]:
        n=comb(m,2)
        lay=[Counter() for _ in range(n+1)]
        for M,v in rows:
            lay[int(M).bit_count()][int(v)]+=1
        assert all(sum(a*b for a,b in c.items())==comb(n,k) for k,c in enumerate(lay))
        assert lay==lay[::-1]
        ans[m]=lay
    return ans

def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0

def check(m,D,lay,seconds):
    n=comb(m,2)
    N=[comb(n,k) for k in range(n+1)]
    w=[1+n-2*k for k in range(n+1)]
    U=sum(a*abs(b) for a,b in zip(N,w))
    target=isqrt(D<<(2*n))+1
    # Degree-j Newton coefficients are integer and constant on graph orbits.
    # Thus their sum is a multiple of the gcd of degree-j orbit sizes.
    # Conversely this lattice contains every degree-D invariant shell profile.
    g=[reduce(gcd,c.keys()) for c in lay]
    B=[[g[j]*choose(n-j,k-j) for k in range(n+1)] for j in range(D+1)]
    # Add an objective column to LLL, narrowing its scale to the loss budget.
    den=1<<40
    mult=[max(1,den//a) for a in N]+[max(1,den//(U-target))]
    M=sp.Matrix([[a*b for a,b in zip(row+[2*sum(x*y for x,y in zip(row,w))],mult)]
                 for row in B])
    R=M.lll(delta=sp.Rational(3,4))
    Z=[[int(a)//b for a,b in zip(row,mult)] for row in R.tolist()]
    assert all(int(R[j,k])==Z[j][k]*mult[k] for j in range(D+1) for k in range(n+2))
    basis=np.array(Z,dtype=float).T
    # All-shell exact orbit-count domains can be modeled with one integer
    # per distinct orbit size (the number of included orbits of that size).
    # Start with small layers; validate the other layers of any witness exactly.
    active=[k for k in range(n+1) if min(k,n-k)<=4]
    aux=[(k,s,c) for k in active for s,c in sorted(lay[k].items())]
    dim=D+1+len(aux)
    A=np.zeros((n+2+len(active),dim))
    A[:n+2,:D+1]=basis/np.array(N+[U-target],dtype=float)[:,None]
    low=[0]*(n+1)+[(target+(1<<n))/(U-target)]
    high=[1]*(n+1)+[(U+(1<<n))/(U-target)]
    for h,k in enumerate(active):
        A[n+2+h,:D+1]=basis[k]/N[k]
        for j,(kk,s,c) in enumerate(aux):
            if k==kk: A[n+2+h,D+1+j]=-s/N[k]
        low.append(0); high.append(0)
    opt=np.zeros(dim)
    opt[:D+1]=-basis[-1]/(1<<n)
    res=milp(opt,integrality=np.ones(dim),
             bounds=Bounds([-np.inf]*(D+1)+[0]*len(aux),
                           [np.inf]*(D+1)+[c for _,_,c in aux]),
             constraints=LinearConstraint(A,low,high),
             options={"time_limit":seconds,"mip_rel_gap":0.0})
    msg=[m,D,res.message.split("(")[0].strip()]
    if res.x is not None:
        z=list(map(lambda x:int(round(x)),res.x[:D+1]))
        L=[sum(zj*row[k] for zj,row in zip(z,Z)) for k in range(n+1)]
        val=2*sum(x*y for x,y in zip(w,L))-(1<<n)
        assert val>=target and all(0<=x<=cap for x,cap in zip(L,N))
        # Bounded subset sum via binary splitting of multiplicities; check
        # only up to the smaller of the requested count and its complement.
        def attainable(k):
            a=min(L[k],N[k]-L[k])
            mask=(1<<(a+1))-1
            bits=1
            for s,c in lay[k].items():
                u=1
                while c:
                    v=min(u,c)
                    if s*v<=a: bits=(bits|(bits<<(s*v))) & mask
                    u*=2; c-=v
            return bits.bit_length()==a+1
        bad=[k for k in range(n+1) if not attainable(k)]
        msg+=["exact numerator",val,"unattainable layers",bad,"profile",L]
    print(*msg,flush=True)

t=monotonic()
inv=inventories()
for m,lay in inv.items():
    print("order",m,"half-inventory (#orbits,gcd)",
          [(sum(c.values()),reduce(gcd,c)) for c in lay[:len(lay)//2+1]],flush=True)
print("inventory seconds",round(monotonic()-t,2),flush=True)
for m,ds,per in [(7,[13,11],25),(8,[1,3,5,7,9,11,13,15,17],13)]:
    for D in ds:
        check(m,D,inv[m],per)
```
