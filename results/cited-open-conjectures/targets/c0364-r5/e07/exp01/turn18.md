```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from math import gcd
import time
import numpy as np

start=time.monotonic()
def lr(a,b,c,cap=None,rows=False):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return [] if rows else 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); n=0; out=[]
    def visit(k):
        nonlocal n
        if k==len(cells):
            n+=1
            if rows: out.append(tuple(tuple(u[l:]) for u,l in zip(grid,a)))
            return
        i,j=cells[k]; lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; grid[i][j]=t+1
            visit(k+1); used[t]-=1
            if n==cap: return
    visit(0)
    return out if rows else n

def mask(s): return sum(1<<(j-1) for j in s)
def flip(m): return int(f"{m:08b}"[::-1],2)
rev=[int(f"{m:07b}"[::-1],2) for m in range(128)]
def bits(x):
    while x: t=x&-x; yield t.bit_length()-1; x^=t
def orb(p): return set(permutations(p))|set(permutations(rev[m] for m in p))
H=[]; coeff={}
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    L={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for u,i in enumerate(S):
        for j in S[u:]:
            for k in by[sum(P[i])+sum(P[j])]:
                n=lr(P[i],P[j],P[k])
                if not n: continue
                l=tuple(9-x for x in k[::-1])
                for a,b in ([(i,j)] if i==j else [(i,j),(j,i)]):
                    coeff[mask(a),mask(b),mask(l)]=n
                    if n==1: H.append(L[a]+L[b]+L[l])
H=np.array(H,dtype=np.int16)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in b) for b in B]
D=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
ac=np.zeros_like(D)
for m,b in enumerate(B): ac[m,D[m]!=0]=[x+y for x,y in zip(b,b[1:])]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
V=[ac@H[:,7*k:7*k+7].T for k in range(3)]
strict=[p for p in pats if (V[0][p[0]]+V[1][p[1]]+V[2][p[2]]).min()>0]
pool=[p for p in strict if sum(m.bit_count() for m in p)>=12]
assert (len(pats),len(strict),len(pool))==(10933,10871,6204)

# A fast Schubert-divisor proposal for primitive rays, including large
# gap sums: raise one Schubert index of a multiplicity-one intersection,
# then evaluate all one-step lowerings by exact LR intersection numbers.
# No generation theorem is assumed. The independent boundary certificate
# below verifies the catalogue separately for each restricted cone.
Tset=set()
for v,n in coeff.items():
    if n!=1: continue
    for s,m in enumerate(v):
        for j in range(7):
            if (m>>j)&3==1:
                t=list(v); t[s]=m+(1<<j); Tset.add(tuple(t))
cat=set()
for t in Tset:
    x=[0]*21
    for s,m in enumerate(t):
        for j in range(7):
            if (m>>j)&3==2:
                u=list(t); u[s]=m-(1<<j)
                x[7*s+j]=coeff.get(tuple(u),0)
    if not any(x): continue
    v=tuple(x)
    vd=sum((v[7*s:7*s+7][::-1] for s in range(3)),())
    cat.add(v); cat.add(vd)
G0=np.array(sorted(cat),dtype=np.int16)
w0=np.tile(np.arange(1,8),3)
assert not np.any(G0@w0%8)
F0=np.vstack((H,np.eye(21,dtype=np.int16)))
sl=F0@G0.T
ok=sl.min(axis=0)>=0
assert np.all(ok)
keep=[]
for i,x in enumerate(G0):
    a=x!=0; g=gcd(*map(int,x))
    if g!=8//gcd(8,int(w0@(x//g))): continue
    T=H[sl[:len(H),i]==0][:,a]
    if len(T)>=sum(a)-1 and np.linalg.matrix_rank(T)==sum(a)-1: keep.append(i)
G0=G0[keep]
active=np.ascontiguousarray((sl[:,keep]==0).T)
del sl
masks=(G0!=0).astype(np.int32)@(1<<np.arange(21,dtype=np.int32))
print("Schubert ray proposals",len(G0),"by total gap sum",sorted(Counter(map(int,G0.sum(axis=1))).items()),
      "seconds",round(time.monotonic()-start,1),flush=True)

def maximal(fs):
    out=[]
    for f in sorted(set(fs),key=int.bit_count,reverse=True):
        if not any(f&g==f for g in out): out.append(f)
    return out
def triple(cols,x):
    xx=[0]*21
    for j,k in zip(cols,x): xx[j]=int(k)
    W=[tuple(sum(xx[7*i+j:7*i+7]) for j in range(8)) for i in range(3)]
    d,r=divmod(sum(map(sum,W)),8); a,c,b=sorted(W,key=sum,reverse=True)
    nu=tuple(d-z for z in c[::-1])
    assert not r and nu[-1]>=0
    return a,b,nu
class Limit(Exception): pass

def basis(p,cap):
    mask=p[0]|(p[1]<<7)|(p[2]<<14); cols=list(bits(mask)); d=len(cols)
    ix=np.flatnonzero((masks&mask)==masks)
    G=G0[ix][:,cols].astype(np.int64)
    if len(G)<d or np.linalg.matrix_rank(G)<d: raise Limit("not spanning")
    F=np.vstack((H[:,cols],np.eye(d,dtype=np.int16)))
    z=active[ix][:,np.r_[np.arange(len(H)),len(H)+np.array(cols)]]
    ix2=np.flatnonzero((z.sum(axis=0)>=d-1)&~z.all(axis=0))
    codes=np.ascontiguousarray(np.packbits(z[:,ix2].T,axis=1,bitorder="little"))
    uniq,idx=np.unique(codes.view(np.dtype((np.void,codes.shape[1]))).ravel(),return_index=True)
    fs={int.from_bytes(codes[i].tobytes(),"little"):ix2[i] for i in idx}
    facets=maximal(fs); whole=(1<<len(G))-1
    order=sorted(range(len(G)),key=lambda i:-sum((f>>i)&1 for f in facets))
    @lru_cache(None)
    def triang(f,k):
        if f.bit_count()==k: return [tuple(bits(f))]
        v=next(i for i in order if f>>i&1)
        children=maximal(g for a in facets if (g:=f&a)!=f and g.bit_count()>=k-1)
        out=[]
        for g in children:
            if not (g>>v)&1: out.extend(tuple(sorted((v,)+s)) for s in triang(g,k-1))
            if len(out)>cap: raise Limit("simplex budget")
        return out
    sims=triang(whole,d)
    if not sims: raise Limit("empty proposal")
    w=np.array(cols)%7+1; j=next(j for j in range(d) if w[j]%2)
    wn=(w*pow(int(w[j]),-1,8))%8
    Z=G.copy(); Z[:,j]=(G@wn)//8
    az=np.concatenate([ac[m][D[m]!=0] for m in p]).astype(np.int64)
    assert np.all(G@wn%8==0) and int(az@wn)%8==0
    az[j]=int(az@wn)//8
    E=np.eye(d,dtype=np.int64)
    ridge={}; strictset=set(); closed=set(map(tuple,G.tolist()))
    for lo in range(0,len(sims),128):
        ss=sims[lo:lo+128]; Y=Z[np.array(ss)]
        det=np.rint(np.linalg.det(Y)).astype(np.int64)
        if min(abs(det))<1 or max(abs(det))>2000: raise Limit("determinant")
        T=np.rint(abs(det[:,None,None])*np.linalg.inv(Y)).astype(np.int64)
        assert np.max(abs(T))<10**8 and np.all(Y@T==abs(det[:,None,None])*E)
        for sim,sdet,A in zip(ss,map(int,det),T):
            h=abs(sdet); sg=1 if sdet>0 else -1
            m=sum(1<<j for j in sim)
            for k,jj in enumerate(sim):
                f=m^(1<<jj)
                if f not in ridge: ridge[f]=sg
                elif ridge[f]==-sg: ridge[f]=0
                else: raise Limit("nonmanifold")
                sg=-sg
            if h==1: reps=[(0,)*d]
            else:
                gs=set(map(tuple,(A%h).tolist())); reps=[(0,)*d]; known=set(reps)
                for u in reps:
                    for v in gs:
                        t=tuple((a+b)%h for a,b in zip(u,v))
                        if t not in known: known.add(t); reps.append(t)
                assert len(reps)==h
            C=np.array(reps,dtype=np.int64); X=G[list(sim)]
            assert not np.any(C@X%h)
            closed.update(map(tuple,(C@X//h).tolist()))
            signs=az@A
            for k in np.flatnonzero(signs==0): signs[k]=next(z for z in A[:,k] if z)
            C=np.where((C==0)&(signs>0),h,C)
            strictset.update(map(tuple,(C@X//h).tolist()))
    for f,s in ridge.items():
        if s and not any(f&g==f for g in facets): raise Limit("unmatched interior facet")
    A=F[[fs[f] for f in facets]].astype(np.int64)
    closed.discard((0,)*d); gens=[]
    for x in sorted(closed,key=lambda x:(sum(x),x)):
        s=A@x
        if not any(np.all(v<=s) for v in gens): gens.append(s)
    Vmin=np.array(gens)
    hist=Counter(); digest=sha256(); weakest=None; low=[]
    for x in sorted(strictset):
        s=A@x
        if np.any(np.all(Vmin<s,axis=1)): continue
        assert min(F@x)>0
        tr=triple(cols,x); tabs=lr(*tr,10,True); n=len(tabs); hist[n]+=1
        digest.update(repr((x,tabs[:4])).encode()+b"\n")
        if weakest is None or n<weakest[0]: weakest=(n,tuple(map(int,x)),tr,tabs[:4])
        if n<4: low.append((x,tr,n))
    assert hist
    return len(G),len(sims),len(gens),hist,digest.digest(),weakest,low

small=sorted((p for p in pool if len(orb(p))<=6),key=lambda p:(len(orb(p)),p))
# Large twelve-element orbits are tested independently; do not identify
# a pilot as one of the log's two unlabeled orbits by its orbit size.
other=sorted((p for p in pool if len(orb(p))==12),
             key=lambda p:(sum(m.bit_count() for m in p),
                           sum(np.count_nonzero(D[m])**2 for m in p),p))
total=Counter(); hist=Counter(); failed=[]; weakest=None; bad=[]; digest=sha256()
for p in small+other:
    if time.monotonic()-start>252: break
    try: rays,sims,hc,dist,ck,weak,low=basis(p,55000 if p in small else 4000)
    except Limit as e:
        failed.append((p,str(e))); continue
    n=len(orb(p)); total[n]+=1; hist.update(dist); bad.extend((p,*v) for v in low)
    digest.update(bytes(p)+ck)
    if weakest is None or weak[0]<weakest[1][0]: weakest=(p,weak)
    if sum(total.values())%50==0 or n==3:
        print("progress",sorted(total.items()),"example",p,"rays/simplices/HB0/HB1",
              rays,sims,hc,sum(dist.values()),"seconds",round(time.monotonic()-start,1),flush=True)
print("complete bases by orbit size",sorted(total.items()),"degree-one checks",sorted(hist.items()),
      "ordered-certificate digest",digest.hexdigest())
print("uncertified size <=6",[(p,s) for p,s in failed if p in small],
      "size-12 failures by reason",dict(Counter(s for p,s in failed if p not in small)))
print("weakest",weakest,"below four",bad[:10],"elapsed",round(time.monotonic()-start,1))
```
