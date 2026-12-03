```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter
import numpy as np
import time

# Rank h is the rank of the full set minus p, not the middle rank k.
# Put f_x(i)=P_x(i)-a_x. The exact pair test is
# max_i(f_x(i)+f_y(i)-i) >= max(0,h_x+h_y-13).
d=13
layers=[(a,b) for a in range(6) for b in range(6-a)]
H=np.array([8192,3172,1588,598,158,26,3172,968,370,112,22,
            1588,370,98,18,598,112,18,158,22,26],dtype=np.int64)
def C(n,i):
    return comb(n,i) if 0<=i<=n else 0
@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))
def rank_cap(a,b,k):
    t=max(2*a,2*k-d+2*b)
    if t>k: return 0
    if t<=max(0,2*k-d): return C(d,k)
    return max(sum(C(t+2*i,j)*C(d-t-2*i,k-j) for j in range(t+i,k+1))
               for i in range(min(k-t,(d-t)//2)+1))
G=np.array([[rank_cap(a,b,k) for k in range(14)] for a,b in layers])
J=np.arange(14,dtype=np.int16)
pr=np.array([[(S&((1<<int(i))-1)).bit_count() for i in J] for S in range(8192)],
            dtype=np.int16)
k0=pr[:,-1]
peak=(2*pr-J).max(axis=1)
ss=[]; ids=[]
for i,(a,b) in enumerate(layers):
    ix=np.flatnonzero(peak>=np.maximum(2*a,2*k0+2*b-d))
    ids.extend([i]*len(ix))
    ss.extend(ix)
ids=np.array(ids)
S=np.array(ss)
A,D=np.array(layers,dtype=np.int16)[ids].T
P=pr[S].T.copy(); K=P[-1]; h=K+D-A
F=P-A; Z=d-J[:,None]-K+P
assert h.min()>=0 and h.max()<=13 and len(h)==28382
cell=ids*14+K
def profile(mask):
    sizes=np.bincount(cell[mask],minlength=14*len(layers)).reshape(-1,14)
    return np.minimum(H,np.minimum(sizes,G).sum(axis=1))
def bits(mask):
    return int.from_bytes(np.packbits(mask,bitorder="little").tobytes(),"little")
offsets=np.searchsorted(ids,np.arange(22))
full=(1<<len(ids))-1
def layercounts(m):
    # Little-endian byte extraction avoids 21 shifts of a large integer.
    raw=m.to_bytes((len(ids)+7)//8,"little")
    return [((int.from_bytes(raw[x//8:(y+7)//8],"little")>>(x%8)) &
             ((1<<(y-x))-1)).bit_count() for x,y in ranges]
ranges=[(int(x),int(y)) for x,y in zip(offsets,offsets[1:])]

# If all members pass a virtual sextic, the boundary upper from turn 2
# applies even if that sextic has zero actual weight. Otherwise there
# is an outsider x of some rank g in 0..13. F_x(j)<=c below. Since
# F_x(i)<=i, F_x(i)<=g, and its increments are in {0,1}, its entire
# path is bounded above by E(i). Every clique member must pass E.
tops=[]
for r in range(7):
    for e in range(2):
        j=2*r+e
        ft=np.minimum(J,j)-r
        ht=j+6-2*r
        good=(F+ft[:,None]-J[:,None]).max(axis=0)>=np.maximum(0,h+ht-d)
        outsiders=[]
        for g in range(14):
            fail=(h==g)&~good
            if not fail.any(): continue
            c=r+max(0,g+ht-d)-1
            assert np.all(F[j,fail]<=c)
            E=np.minimum(np.minimum(J,g),c+np.maximum(0,J-j))
            assert np.all(F[:,fail]<=E[:,None])
            container=(F+E[:,None]-J[:,None]).max(axis=0)>=np.maximum(0,h+g-d)
            assert np.all(container[fail])
            outsiders.append((g,bits(fail),bits(container)))
        tops.append((r,e,bits(good),outsiders))

# Recompute the zero-sextic residue, at first using its plain layer bound.
ab=np.array([(p,q) for p in range(2,487) for q in range(p,487)],dtype=np.int64)
ch=np.array([[C(n,i) for i in range(7)] for n in range(487)],dtype=np.int64)
ls=np.array([[L(n+2*i,i) for i in range(7)] for n in range(487)],dtype=np.int64)
p,q=ab.T
ww=np.stack([ch[p,a]*ch[q,b] for a,b in layers],axis=1)
prod=2*ls[p]*ls[q,::-1]
best0=prod.max(axis=1)
ix=np.flatnonzero(ww@H>best0)
ab=ab[ix]; w=ww[ix]; best=best0[ix]; prod=prod[ix]
p,q=ab.T
del ww
@cache
def boundary(p,q,r):
    t=6-r; u=p+2*r; v=q+2*t+1; z=t+1
    return L(u,r)*L(v,t)+sum(C(u,i)*C(v,z)*max(i*v,z*u)//(u*v)
                               for i in range(r+1))
eligible=np.array([[boundary(int(y),int(x),6-r) if e else boundary(int(x),int(y),r)
                    for r,e,_,_ in tops] for x,y in ab],dtype=np.int64)<=best[:,None]
print("eligible virtual-sextic cuts per pair, min/max:",eligible.sum(axis=1).min(),
      eligible.sum(axis=1).max(),flush=True)

nodes=[]
for U in range(6):
    for V in range(6):
        base=(A<=U)&(D<=V)&(K>=A+U)&(K<=13-D-V)
        for jj in np.unique(K[base&(A==U)]):
            j=int(jj)
            m=base&((A<U)|(K>=j))&(P[j]>=A+U)&(Z[j]>=D)
            for ll in np.unique(K[m&(D==V)]):
                ell=int(ll)
                v=m&((D<V)|(K<=ell))&(P[ell]>=A)&(Z[ell]>=D+V)
                if not ((v&(A==U)&(K==j)).any() and (v&(D==V)&(K==ell)).any()):
                    continue
                cap=profile(v)
                live=np.flatnonzero((p>=U)&(q>=V)&(w@cap>best))
                if live.size:
                    nodes.append(((U,V,j,ell),bits(v),cap,live))
assert len(nodes)==555 and sum(len(n[3]) for n in nodes)==9516
print("starting anchor nodes/leaves",len(nodes),9516,flush=True)

# For each upper certificate the cut index, outsider rank, and masks
# are deterministic. Keep the actual cut chosen, not a transcript hash.
# Evaluate all 14 cuts at the root of each node with componentwise
# layer counts, capped by the already certified parent profile.
res=[]
cert=Counter()
chosen=Counter()
remaining=Counter()
maxgap=[]
for key,m,cap,live in nodes:
    W=w[live]; target=best[live]
    least=W@cap
    witness=np.full(len(live),-1,dtype=np.int16)
    for t,(r,e,good,out) in enumerate(tops):
        use=eligible[live,t]&(least>target)
        if not use.any(): continue
        masks=[m&b for g,a,b in out if m&a]
        vecs=[np.minimum(cap,layercounts(mm)) for mm in masks]
        worst=(W@np.array(vecs).T).max(axis=1) if vecs else np.zeros(len(W),dtype=np.int64)
        # When all members pass the virtual sextic we use the boundary
        # certificate, so only outsider-child upper bounds need exceed B.
        upd=use&(worst<least)
        least[upd]=worst[upd]; witness[upd]=t
    ok=least<=target
    for t in witness[ok]:
        chosen[int(t)]+=1
    cert[key]=sum((int(i)+1)*(int(t)+1) for i,t in zip(live[ok],witness[ok]))
    for i,val in zip(live[~ok],least[~ok]):
        res.append((key,int(i),int(val)))
        remaining[key]+=1
    if ok.any():
        b=np.flatnonzero(ok)[np.argmax(least[ok]/target[ok])]
        maxgap.append((Fraction(int(least[b]),int(target[b])),key,
                       tuple(map(int,ab[live[b]])),int(least[b]),int(target[b]),int(witness[b])))
print("one-level blocker certificates, first successful cut index counts:",sorted(chosen.items()))
print("residual anchor nodes, leaves, distinct pairs:",
      len(remaining),len(res),len({i for _,i,_ in res}))
print("most frequent residual anchors:",remaining.most_common(16))
print("tight certified outsider bounds (ratio,quad,pair,U,B,cut):",sorted(maxgap,reverse=True)[:6])
order=[]
for i in {i for _,i,_ in res}:
    vv=sorted(map(int,prod[i]),reverse=True)
    order.append((Fraction(vv[0]-vv[1],vv[0]),i))
for _,i in sorted(order)[:16]:
    vals=[(v,k) for k,z,v in res if z==i]
    print("remaining p,q,B,number of anchors,largest outsider bound and anchor:",
          *map(int,ab[i]),int(best[i]),len(vals),max(vals))
```
