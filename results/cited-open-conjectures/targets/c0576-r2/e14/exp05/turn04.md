```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from math import factorial, prod, lcm
import numpy as np
from scipy.optimize import linprog

E = 255
def sub(f,g): return f & g == f
line = 225  # bits 0,5,6,7
lines = {line}
for i,j in combinations(range(1,8),2):
    m = sum(1 << (k-1) for k in (i,j,i^j))
    if not sub(m,line): lines.add(m)
for i in range(1,8):
    m = 128 | (1 << (i-1))
    if not sub(m,line): lines.add(m)
def primal(m):
    return m.bit_count() if m.bit_count()<2 else 2 if any(sub(m,l) for l in lines) else 3
r = [m.bit_count()-3+primal(E^m) for m in range(256)]
F = [m for m in range(256) if all(r[m|b]>r[m] for b in (1<<j for j in range(8)) if not m&b)]
T,H = [13,30,44,76,140],[62,94,77,108,173,204]
assert set(T+H+[31,158]) == {f for f in F if sub(12,f) and r[f] in (3,4)}
grid = np.array(list(product(range(7),repeat=5)),dtype=np.int16)
cuts = [(p,b,[g for g in F if sub(p,g) and sub(g,b) and r[g]==r[p]+1])
        for p in F for b in F if sub(p,b) and r[b]-r[p]==2]
cuts.sort(key=lambda c:(c[:2]!=(30,E),c[:2]))
assert set(cuts[0][2])=={31,62,94,158}

data=bytearray()
for u,v in product(range(1,4),repeat=2):
    base={f:u*int(sub(3,f))+v*int(sub(12,f)) for f in F}
    base.update({31:5,158:5,E:8,**{}})
    for f in T+H: base[f]=0
    lo=np.zeros((len(grid),6),dtype=np.int16)
    top={}
    valid=np.ones(len(grid),dtype=bool)
    for p,b,mid in cuts:
        w=Counter(mid); w[p]-=len(mid)-1; w[b]-=1
        lhs=sum(w[f]*base[f] for f in w)+sum(w[f]*grid[:,i] for i,f in enumerate(T) if w[f])
        if b in H:
            j=H.index(b); lo[:,j]=np.maximum(lo[:,j],lhs)
        else:
            s=tuple(i for i,f in enumerate(H) if w[f])
            if s:
                assert b==E and all(w[H[i]]==1 for i in s)
                top[s]=np.minimum(top.get(s,100),-lhs)
            else: valid &= lhs<=0
    valid &= (lo<=6).all(axis=1)
    for s,cap in top.items(): valid &= lo[:,s].sum(axis=1)<=cap
    sets=list(top)
    idx=[[k for k,s in enumerate(sets) if j in s] for j in range(6)]
    for n in np.flatnonzero(valid):
        h=lo[n].tolist()
        caps=[int(np.broadcast_to(top[s],(len(grid),))[n])-sum(h[j] for j in s) for s in sets]
        prefix=bytes([u,v]+grid[n].tolist())
        def visit(j):
            if j==6:
                data.extend(prefix); data.extend(h); return
            basej=h[j]; ks=idx[j]
            mx=min([6-basej]+[caps[k] for k in ks])
            for inc in range(mx+1):
                h[j]=basej+inc; visit(j+1)
                if inc<mx:
                    for k in ks: caps[k]-=1
            for k in ks: caps[k]+=mx
            h[j]=basej
        visit(0)
rows=np.frombuffer(data,dtype=np.uint8).reshape(-1,13).astype(np.int64)
assert len(rows)==10915
z={g:rows[:,0]*int(sub(3,g))+rows[:,1]*int(sub(12,g)) for g in F}
for j,g in enumerate(T+H,2): z[g]=rows[:,j]
for g,val in ((31,5),(158,5),(E,8)): z[g]=np.full(len(rows),val,dtype=np.int64)
assert all(np.all(z[g]>=z[f]) for g in F for f in F if sub(f,g))
S=sorted([3,12]+T+H+[31,158,E],key=lambda x:(r[x],x))
t={}
for g in S: t[g]=z[g]-sum(t[f] for f in t if sub(f,g))
for g in F: assert np.all(z[g]==sum(t[f] for f in S if sub(f,g)))

def admissible(fs):
    for k in range(1,len(fs)+1):
        for q in combinations(fs,k):
            g=0
            for f in q: g |= f
            if r[g]<=k: return False
    return True
B,P={},{}
for f in S:
    b=power=np.ones(len(rows),dtype=np.int64)
    for j in range(1,5):
        b=b*(t[f]-j+1)//j; power=power*t[f]
        B[f,j],P[f,j]=b,power
Q=np.ones(len(rows),dtype=np.int64); V=np.zeros_like(Q)
counts=[]
for k in range(1,5):
    n=0
    for fs in combinations_with_replacement(S,k):
        if not admissible(fs): continue
        n+=1; m=Counter(fs)
        Q+=(-1)**k*prod(B[f,j] for f,j in m.items())
        if k==4:
            V+=(24//prod(factorial(j) for j in m.values()))*prod(P[f,j] for f,j in m.items())
    counts.append(n)
def signs(sel):
    return sorted(Counter(zip(np.sign(V[sel]).tolist(),np.sign(Q[sel]).tolist())).items())
print("admissible counts",counts,"after gap-two",signs(np.arange(len(rows))),flush=True)

# LP proposes primal and dual vertices. Only cleared-denominator integer
# packing inequalities and supply witnesses decide interval membership.
def clear(v):
    fr=[Fraction(float(a)).limit_denominator(10000) for a in v]
    den=lcm(*(x.denominator for x in fr))
    return np.array([int(x*den) for x in fr],dtype=np.int64),den
intervals=[(p,b) for p in F for b in F if sub(p,b) and r[b]-r[p]>=3]
intervals.sort(key=lambda pb:(pb!=(12,E),r[pb[1]]-r[pb[0]],pb))
alive=np.arange(len(rows)); calls=0; rejections=[]
for p,b in intervals:
    if not len(alive): break
    mid=[g for g in F if g!=p and g!=b and sub(p,g) and sub(g,b) and np.any(z[g][alive]>z[p][alive])]
    if not mid: continue
    bits=[1<<j for j in range(8) if ((b^p)>>j)&1]
    A=np.array([[int(bool(g&i)) for i in bits] for g in mid],dtype=np.int64)
    mat,inv=np.unique(np.column_stack([z[g][alive]-z[p][alive] for g in [b]+mid]),
                      axis=0,return_inverse=True)
    cap=mat[:,0]; d=mat[:,1:]
    status=np.where(np.any(d,axis=1),0,1)
    while np.any(status==0):
        ix=np.flatnonzero(status==0)
        i=ix[0]
        sol=linprog(np.ones(len(bits)),A_ub=-A,b_ub=-d[i],bounds=(0,None),method="highs")
        assert sol.success
        x,xd=clear(sol.x); y,yd=clear(-sol.ineqlin.marginals)
        assert (x>=0).all() and (A@x>=xd*d[i]).all()
        assert (y>=0).all() and (A.T@y<=yd).all()
        sx=x.sum()
        assert sx>0 and sx*yd==xd*(d[i]@y)
        bad=d[ix]@y>cap[ix]*yd
        good=(d[ix]*sx<=(A@x)[None,:]*cap[ix,None]).all(axis=1)
        assert not (bad&good).any()
        status[ix[bad]]=-1; status[ix[good]]=1
        assert status[i]!=0
        calls+=1
    keep=status[inv.reshape(-1)]==1
    if not keep.all():
        rejections.append((p,b,int((~keep).sum()),int(((V[alive]>0)&(Q[alive]<0)&~keep).sum())))
    alive=alive[keep]
print("intervals of gap >=3",len(intervals),"exact LP vertex pairs",calls,"rejections (P,B,all,big-score negative)",rejections)
print("nef",len(alive),"signs",signs(alive))
for u,v in product(range(1,4),repeat=2):
    s=alive[(rows[alive,0]==u)&(rows[alive,1]==v)]
    big=s[V[s]>0]
    print((u,v),"nef/big/minQ",len(s),len(big),min(Q[big],default=None))
big=alive[V[alive]>0]
if len(big):
    q=Q[big].min(); tied=big[Q[big]==q]; i=tied[np.argmax(V[tied])]
    print("best nef row; columns u,v,T,H",rows[i].tolist(),"V,Q",int(V[i]),int(Q[i]),"ties",len(tied))
neg=np.flatnonzero((V>0)&(Q<0))
if len(neg):
    i=min(neg,key=lambda i:(Q[i],-V[i]))
    print("best before full intervals",rows[i].tolist(),int(V[i]),int(Q[i]))
```
