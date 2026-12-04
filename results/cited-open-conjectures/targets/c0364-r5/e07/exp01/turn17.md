```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
from hashlib import sha256
import time, numpy as np

start=time.monotonic()
def lr(a,b,c,cap=10,rows=False):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return [] if rows else 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); n=0; out=[]
    def visit(k):
        nonlocal n
        if k==len(cells):
            n+=1
            if rows: out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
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

H=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    L={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for k,i in enumerate(S):
        for j in S[k:]:
            for o in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[o],2)!=1: continue
                l=tuple(9-x for x in o[::-1]); H.append(L[i]+L[j]+L[l])
                if i!=j: H.append(L[j]+L[i]+L[l])
H=np.array(H,dtype=np.int16)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in b) for b in B]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def orbit(p): return set(permutations(p))|set(permutations(rev[m] for m in p))
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933
strict=[]
D=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
ac=np.zeros_like(D)
for m,b in enumerate(B): ac[m,D[m]!=0]=[x+y for x,y in zip(b,b[1:])]
V=[ac@H[:,7*k:7*k+7].T for k in range(3)]
for p in pats:
    if min((V[0][p[0]]+V[1][p[1]]+V[2][p[2]]).tolist())>0: strict.append(p)
assert len(strict)==10871
pool=[p for p in strict if sum(m.bit_count() for m in p)>=12]
print("strict surviving-gap orbits by orbit size",sorted(Counter(len(orbit(p)) for p in pool).items()),flush=True)

# Generate ONE global proposal catalogue. Setting some gaps to zero is a
# face operation: an extreme ray of a restricted cone is an extreme ray
# of the full cone. Width cutoff only affects speed, never certification.
K=10
groups=[]; weights=[]
for k in range(1+K//2):
    ix=[]
    for t in combinations_with_replacement(range(7),k):
        ix.append(len(weights)); weights.append(tuple(t.count(j) for j in range(7)))
    groups.append(np.array(ix))
W=np.array(weights,dtype=np.int16)
size=(W@np.arange(1,8))%8
WD={v:i for i,v in enumerate(weights)}
dual=np.array([WD[v[::-1]] for v in weights])
side=[W@H[:,7*k:7*k+7].T for k in range(3)]
global_rays=set(); nr=Counter()
for w1 in range(K//3+1):
    for w2 in range(w1,(K-w1)//2+1):
        for w3 in range(w2,min(K-w1-w2,w1+w2)+1):
            if w1+w2+w3==0: continue
            for i in groups[w1]:
                for j in groups[w2]:
                    if i>j: continue
                    C=groups[w3]
                    C=C[(C>=j)&((size[i]+size[j]+size[C])%8==0)]
                    if not len(C): continue
                    base=side[0][i]+side[1][j]
                    for batch in np.array_split(C,max(1,(len(C)+31)//32)):
                        sl=base+side[2][batch]
                        for bi in np.flatnonzero(sl.min(axis=1)>=0):
                            k=batch[bi]
                            if (i,j,k)>tuple(sorted((dual[i],dual[j],dual[k]))): continue
                            t=(weights[i],weights[j],weights[k])
                            x=np.array(sum(t,()))
                            g=gcd(*map(int,x)); prim=x//g
                            if g!=8//gcd(8,int(prim@np.tile(np.arange(1,8),3))): continue
                            T=H[sl[bi]==0][:,x!=0]; d=int((x!=0).sum())
                            if len(T)<d-1 or (d>1 and np.linalg.matrix_rank(T)!=d-1): continue
                            nr[w1+w2+w3]+=1
                            for q in set(permutations(t))|set(permutations(v[::-1] for v in t)):
                                global_rays.add(bytes(sum(q,())))
R0=np.array([list(x) for x in sorted(global_rays)],dtype=np.int16)
M0=(R0!=0).astype(np.int32)@(1<<np.arange(21,dtype=np.int32))
print("global proposed primitive rays",len(R0),"by gap sum up to symmetry",sorted(nr.items()),
      "seconds",round(time.monotonic()-start,1),flush=True)

def pack(z): return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")
def bits(x):
    while x: t=x&-x; yield t.bit_length()-1; x^=t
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
    nu=tuple(d-v for v in c[::-1])
    assert not r and nu[-1]>=0
    return a,b,nu

class Unfinished(Exception): pass
def basis(p,limit=12000):
    mask=p[0]|(p[1]<<7)|(p[2]<<14); cols=list(bits(mask)); d=len(cols)
    G=R0[(M0&mask)==M0][:,cols].astype(np.int64)
    F=np.vstack((H[:,cols],np.eye(d,dtype=np.int16)))
    if len(G)<d or np.linalg.matrix_rank(G)<d: raise Unfinished("not spanning")
    V=F@G.T
    assert V.min()>=0 and not np.any(~V.any(axis=1))
    fs={}
    for i in np.flatnonzero(np.count_nonzero(V==0,axis=1)>=d-1):
        fs[pack(V[i]==0)]=i
    facets=maximal(fs); whole=(1<<len(G))-1
    # A SINGLE global vertex order is essential. Face-dependent apex
    # heuristics can triangulate the same ridge differently on its two sides.
    order=sorted(range(len(G)),key=lambda i:-sum((f>>i)&1 for f in facets))
    @lru_cache(None)
    def triang(f,k):
        if f.bit_count()==k: return [tuple(bits(f))]
        v=next(i for i in order if f>>i&1)
        children=maximal(g for a in facets if (g:=f&a)!=f and g.bit_count()>=k-1)
        out=[]
        for g in children:
            if not (g>>v)&1: out.extend(tuple(sorted((v,)+s)) for s in triang(g,k-1))
            if len(out)>limit: raise Unfinished("simplex budget")
        return out
    sims=triang(whole,d)
    if not sims: raise Unfinished("empty proposal")
    assert len(set(sims))==len(sims)
    w=np.array(cols)%7+1; j=next(j for j in range(d) if w[j]%2)
    wn=(w*pow(int(w[j]),-1,8))%8
    Z=G.copy(); Z[:,j]=(G@wn)//8
    az=np.concatenate([ac[m][D[m]!=0] for m in p]).astype(np.int64)
    assert np.all(G@wn%8==0) and int(az@wn)%8==0
    az[j]=int(az@wn)//8
    E=np.eye(d,dtype=np.int64)
    ridge={}; strictset=set(); closed=set(map(tuple,G.tolist())); dets=Counter()
    for lo in range(0,len(sims),128):
        ss=sims[lo:lo+128]; Y=Z[np.array(ss)]
        det=np.rint(abs(np.linalg.det(Y))).astype(np.int64)
        if min(det)<1 or max(det)>2000: raise Unfinished("determinant")
        T=np.rint(det[:,None,None]*np.linalg.inv(Y)).astype(np.int64)
        assert np.max(abs(T))<10**8 and np.all(Y@T==det[:,None,None]*E)
        for sim,h,A in zip(ss,map(int,det),T):
            dets[h]+=1
            for k in range(d):
                f=sim[:k]+sim[k+1:]
                if f not in ridge: ridge[f]=A[:,k].copy()
                elif ridge[f] is not None and int(Z[sim[k]]@ridge[f])<0: ridge[f]=None
                else: raise Unfinished("nonmanifold")
            if h==1: reps=[(0,)*d]
            else:
                gs=set(map(tuple,(A%h).tolist())); reps=[(0,)*d]; known=set(reps)
                for u in reps:
                    for v in gs:
                        z=tuple((a+b)%h for a,b in zip(u,v))
                        if z not in known: known.add(z); reps.append(z)
                assert len(reps)==h
            C=np.array(reps,dtype=np.int64); X=G[list(sim)]
            assert not np.any(C@X%h)
            closed.update(map(tuple,(C@X//h).tolist()))
            signs=az@A
            for k in np.flatnonzero(signs==0): signs[k]=next(z for z in A[:,k] if z)
            C=np.where((C==0)&(signs>0),h,C)
            strictset.update(map(tuple,(C@X//h).tolist()))
    for f,v in ridge.items():
        if v is not None:
            m=sum(1<<j for j in f)
            if not any(m&g==m for g in facets): raise Unfinished("unmatched interior facet")
    # Every unmatched face is on a verified input boundary, so there is no
    # missing open region. The half-open parallelepipeds now cover all strict
    # lattice points modulo closed summands.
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
        tr=triple(cols,x); n=lr(*tr); hist[n]+=1
        tabs=lr(*tr,4,True)
        digest.update(repr((x,tabs)).encode()+b"\n")
        if weakest is None or n<weakest[0]: weakest=(n,x,tr,tabs)
        if n<4: low.append((x,tr,n))
    assert hist
    return len(G),len(sims),len(gens),hist,digest.hexdigest(),weakest,low

pilots=[(69,77,91),(35,78,107),(71,77,79),(41,42,42),(21,42,42),(38,42,42)]
rep6=sorted((p for p in pool if len(orbit(p))==6),
            key=lambda p:(sum(m.bit_count() for m in p),p))
jobs=list(dict.fromkeys(pilots+rep6))
done=[]; failures=Counter(); counts=Counter(); weak=None; bad=[]
for p in jobs:
    if time.monotonic()-start>245: break
    try: rays,sims,hc,dist,ck,weakest,low=basis(p,5000 if p not in pilots else 16000)
    except Unfinished as e:
        failures[str(e)]+=1; continue
    done.append(p); counts.update(dist); bad.extend((p,*v) for v in low)
    if weak is None or weakest[0]<weak[0]: weak=weakest
    if p in pilots or len(done)%25==0:
        print("COMPLETE",p,"rays/simplices/closed generators",rays,sims,hc,
              "degree-one coefficients (10 means >=10)",sorted(dist.items()),
              "basis+witness SHA256",ck,flush=True)
print("completed",len(done),"including",len(set(done)&set(rep6)),"of",len(rep6),
      "surviving-gap size-six orbits; uncertified attempts",dict(failures))
print("degree-one elements checked",sum(counts.values()),"coefficients",sorted(counts.items()))
print("below four",bad[:15],"weakest certificate",weak)
print("elapsed",round(time.monotonic()-start,1))
```
