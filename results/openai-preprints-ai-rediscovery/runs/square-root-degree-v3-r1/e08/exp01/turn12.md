```python
from math import comb, gcd
from collections import Counter
from functools import reduce
from itertools import permutations
from time import monotonic
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from pysat.solvers import Solver

# Lift the prime-cycle tests to full 2-adic Newton equations on orbit bits.
# Write s_H for an orbit size and I[J,H] for the number of copies of H
# inside the representative J. Double counting gives
#       s_J I[J,H] = s_H (# copies of J above a fixed H).
# Thus for t_J=v2(s_J)<=q, the degree equation on J modulo
# 2^(1+q-t_J) involves ONLY bits with v2(s_H)<=q. This retains genuine
# 4-,8-,16-adic information that linear elimination over F2 discarded.
# Similarly, the exact shell masses give equations modulo 2^(q+1).
samples=[
(13,0x63b85ff2165f28db,[1,28,0,0,9730,84588,376740,1163676,2915955,6451200,12702438,21441840,29790936,32995900,28213020,17737356,7427875,1571472,20160,187460,299670,153000,30240,840,1785,1540,378,28,0]),
(13,0x63b85ff2165f28db,[1,28,0,0,9520,82488,369600,1164096,2995965,6728820,13120478,21472920,28637196,30455180,25220940,15618876,6643455,1541232,34440,51100,149940,82860,16660,2100,2835,1680,378,28,0]),
(13,0x8c16a82ffb05f87e,[0,28,168,1260,12985,85008,366940,1175644,3042522,6700680,12853554,21392952,30099279,34387472,30306720,19141304,7486556,1104348,11844,658140,748503,350976,70420,1260,490,1120,210,0,1]),
(15,None,[0,28,0,0,2800,29820,217196,1004204,3068646,6906620,12919536,21447468,30415385,33693660,26723400,13680772,3567200,25368,3248,212100,85806,1400,812,3360,770,0,0,0,1])]
def edges(m):return [(i,j) for j in range(m) for i in range(j)]
def eid(a,b):
    if a>b:a,b=b,a
    return b*(b-1)//2+a
E=edges(8)
def mask(es):return sum(1<<eid(a,b) for a,b in es)
def unions(es):
    v=np.zeros(1<<len(es),np.int32)
    for i,e in enumerate(es):v[1<<i:2<<i]=v[:1<<i]|e
    return v
def inventory():
    gs=[g for g in nx.graph_atlas_g() if len(g)==7]
    par=np.array([mask(g.edges()) for g in gs],np.int32)
    perms=np.array(list(permutations(range(7))),np.int32)
    pe=np.array([[1<<eid(p[i],p[j]) for i,j in edges(7)] for p in perms],np.int32)
    ip=np.argsort(perms,axis=1)
    back=np.zeros((5040,128),np.uint8)
    for s in range(1,128):
        b=s&-s
        back[:,s]=back[:,s-b] | (1 << ip[:,b.bit_length()-1])
    ci=np.full(1<<21,-1,np.int16);pi=np.zeros(1<<21,np.int16)
    stars=np.zeros((len(gs),128),np.uint8);sz=np.zeros(len(gs),np.int32)
    seq=np.arange(5040,dtype=np.int16)
    for g,M in enumerate(par):
        ims=np.bitwise_or.reduce(pe[:,[i for i in range(21) if M>>i&1]],axis=1,initial=0)
        aut=np.flatnonzero(ims==M)
        sz[g]=5040//len(aut);ci[ims]=g;pi[ims]=seq
        stars[g]=back[aut].min(axis=0)
    assert np.all(ci>=0)
    def canon(H):
        H=np.asarray(H,dtype=np.int32);key=np.full(len(H),2**30,np.int32)
        for r in range(8):
            def sw(i):return 7 if i==r else r if i==7 else i
            M=np.zeros_like(H)
            for t,(i,j) in enumerate(E):M|=((H>>t)&1)<<eid(sw(i),sw(j))
            lo,hi=M&((1<<21)-1),M>>21
            g=ci[lo].astype(np.int32)
            key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
        return key
    H=((np.arange(128,dtype=np.int32)[None,:]<<21)|par[:,None]).ravel()
    keys,idx=np.unique(canon(H),return_inverse=True)
    sizes=np.zeros(len(keys),np.int64)
    np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    reps=par[keys//128]|((keys%128)<<21)
    wt=np.array([int(h).bit_count() for h in reps])
    return lambda v:np.searchsorted(keys,canon(v)),sizes,wt,reps
canon,sz,wt,reps=inventory()
def action(p):
    perm=[(i+1)%p if i<p else i for i in range(8)]
    rem=set(range(28));out=[]
    while rem:
        j=min(rem);h=0
        while j in rem:
            h|=1<<j;rem.remove(j)
            a,b=E[j];j=eid(perm[a],perm[b])
        out.append(h)
    return out
pin=np.unique(np.r_[canon(unions(action(5))),canon(unions(action(7)))])
def forced(flags,L):
    known=np.full(len(sz),-1,np.int8)
    if flags is not None:known[pin]=[flags>>i&1 for i in range(64)]
    for k in range(29):
        free=np.flatnonzero((wt==k)&(known==-1))
        target=L[k]-int(sz[(wt==k)&(known==1)].sum())
        tot=int(sz[free].sum())
        if not len(free):
            assert target==0
            continue
        minority=int(target>tot-target);target=min(target,tot-target)
        counts=Counter(map(int,sz[free]))
        g=reduce(gcd,counts)
        if target%g:return None
        cap=target//g
        def reachable(skip):
            bits=1;cut=(1<<(cap+1))-1
            for v,num in counts.items():
                m=num-int(v==skip);step=1
                while m:
                    h=min(step,m);d=h*(v//g)
                    if d<=cap:bits=(bits | bits<<d)&cut
                    m-=h;step*=2
            return bits
        for v in counts:
            t=reachable(v)
            absent=t>>cap&1
            present=cap>=v//g and t>>(cap-v//g)&1
            if not (absent or present):return None
            if not (absent and present):known[free[sz[free]==v]]=minority^int(present)
    return known

# Exact integer incidences by successively deleting one edge. To count
# copies H in J this counts every copy exactly |J|-|H| times.
ticks=monotonic()
levels=[np.flatnonzero(wt==k) for k in range(29)]
down=[None]
for k in range(1,29):
    h=reps[levels[k]]
    i,j=np.nonzero(((h[:,None]>>np.arange(28))&1))
    v=canon(h[i]^(1<<j))
    J=np.searchsorted(levels[k-1],v)
    assert np.all(levels[k-1][J]==v)
    down.append(csr_matrix((np.ones(len(i),np.int64),(i,J)),
                           shape=(len(h),len(levels[k-1]))))
comp=canon(((1<<28)-1)^reps)
assert np.all(comp[comp]==np.arange(len(sz)))
t=np.array([(int(s)&-int(s)).bit_length()-1 for s in sz])
Q=4
act=np.flatnonzero(t<=Q)
pos=np.full(len(sz),-1,int);pos[act]=np.arange(len(act))
I=np.zeros((len(act),len(act)),np.int32)
for k0 in range(29):
    col=levels[k0][t[levels[k0]]<=Q]
    if not len(col):continue
    V=np.zeros((len(levels[k0]),len(col)),np.int64)
    V[np.searchsorted(levels[k0],col),np.arange(len(col))]=1
    for k in range(k0,29):
        if k>k0:
            V=down[k]@V
            assert np.all(V%(k-k0)==0)
            V//=k-k0
        u=np.flatnonzero(t[levels[k]]<=Q)
        I[np.ix_(pos[levels[k][u]],pos[col])]=V[u]
print("v2 strata sizes",np.bincount(t).tolist(),"incidence shape",I.shape,
      "seconds",round(monotonic()-ticks,2),flush=True)

# Exact binary adders with shared XOR/AND/majority gates. A modular sum
# discards carries only from its highest bit. SAT models are independently
# checked against the integer incidences and modular masses.
def run(D,L,known,q,conflicts):
    a=act[t[act]<=q];ids=pos[a];m=len(a);where=np.full(len(sz),-1,int)
    where[a]=np.arange(m)
    vv=known[a]
    assert np.all(where[comp[a]]>=0)
    if m<1:return
    cache={};nv=m
    with Solver(name='cadical195') as sol:
        def gate(name,vs):
            nonlocal nv
            v=tuple(sorted(map(int,vs)));key=name,v
            if key in cache:return cache[key]
            nv+=1;z=nv
            if name=='xor':
                i,j=v
                for c in ([i,j,-z],[-i,-j,-z],[i,-j,z],[-i,j,z]):sol.add_clause(c)
            elif name=='and':
                i,j=v
                for c in ([-i,-j,z],[i,-z],[j,-z]):sol.add_clause(c)
            else:
                i,j,k=v
                for g,h in ((i,j),(i,k),(j,k)):
                    sol.add_clause([-g,-h,z]);sol.add_clause([g,h,-z])
            cache[key]=z
            return z
        def equation(v,r,e):
            M=(1<<e)-1;v=np.asarray(v,dtype=np.int64)&M
            r=(r-int(v[vv==1].sum()))&M
            v[vv>=0]=0
            cols=[list(map(int,np.flatnonzero(v&(1<<i))+1)) for i in range(e)]
            for i,ls in enumerate(cols):
                while len(ls)>=2:
                    x=ls.pop();y=ls.pop();s=gate('xor',(x,y))
                    if ls:
                        z=ls.pop()
                        if i+1<e:cols[i+1].append(gate('maj',(x,y,z)))
                        ls.append(gate('xor',(s,z)))
                    else:
                        if i+1<e:cols[i+1].append(gate('and',(x,y)))
                        ls.append(s)
                if ls:sol.add_clause([ls[0] if r>>i&1 else -ls[0]])
                elif r>>i&1:sol.add_clause([])
        for j in range(m):
            if vv[j]>=0:sol.add_clause([j+1 if vv[j] else -j-1])
        for k in range(29):equation(np.where(wt[a]==k,sz[a],0),L[k],q+1)
        sign=1-2*(wt[a]%2);rc=where[comp[a]];rows=[]
        for i in sorted(np.flatnonzero(wt[a]>D),key=lambda j:(t[a[j]],wt[a[j]])):
            h=I[ids[i],ids].astype(np.int64)*sign
            e=int(q+1-t[a[i]])
            rows.append((h,e))
            equation(h,0,e);equation(h[rc],0,e)
        sol.conf_budget(conflicts)
        st=sol.solve_limited()
        if st:
            mod=set(sol.get_model())
            b=np.array([int(j in mod) for j in range(1,m+1)],np.int64)
            assert np.all((vv<0)|(vv==b))
            assert all((L[k]-sz[a][wt[a]==k]@b[wt[a]==k])%(1<<(q+1))==0 for k in range(29))
            assert all((h@b)%(1<<e)==0 and (h@b[rc])%(1<<e)==0 for h,e in rows)
        return st, len(rows), int((vv<0).sum()),nv,sol.accum_stats()['conflicts']

for j,(D,flags,L) in enumerate(samples):
    known=forced(flags,L)
    if known is None:
        print("sample",j+1,"already unattainable on one shell",flush=True);continue
    for q in range(Q+1):
        tic=monotonic()
        r=run(D,L,known,q,4000 if q<4 else 500)
        print("sample",j+1,"q",q,"status,rows,unknowns,cnfvars,conflicts",r,
              "sec",round(monotonic()-tic,2),flush=True)
        if r[0] is False:break
```
