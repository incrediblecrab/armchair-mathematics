```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import reduce
from math import gcd
import time
import numpy as np

start=time.monotonic()
def lr(a,b,c,cap=2):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); n=0
    def visit(k):
        nonlocal n
        if k==len(cells): n+=1; return
        i,j=cells[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            grid[i][j]=t+1; used[t]+=1
            visit(k+1); used[t]-=1
            if n==cap: return
    visit(0); return n

H=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    C={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k])!=1: continue
                l=tuple(9-x for x in k[::-1])
                H.append(C[i]+C[j]+C[l])
                if i!=j: H.append(C[j]+C[i]+C[l])
H=np.array(H,dtype=np.int64)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in b) for b in B]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        k=x&-x; yield k.bit_length()-1; x^=k

# Exact double description of the CLOSED cone. Its primitive rays alone
# suffice to bound all degree-one generators: triangulate the closed cone,
# open the outer boundary, and take one semiopen parallelepiped per simplex.
# This avoids the large intermediate Hilbert bases of halfspace completion.
class Limit(Exception): pass
def rays(F,deadline):
    d=F.shape[1]
    G=np.eye(d,dtype=np.int64)
    U=F//np.gcd.reduce(abs(F),axis=1)[:,None]
    todo=np.unique(U[np.any(U<0,axis=1)],axis=0)
    active=list(np.eye(d,dtype=np.int64))
    while len(todo):
        if time.monotonic()>deadline: raise Limit(("ray time",len(G),len(todo)))
        sl=todo@G.T
        neg=(sl<0).sum(axis=1)
        keep=neg>0
        if not keep.any(): break
        todo,sl,neg=todo[keep],sl[keep],neg[keep]
        pos=(sl>0).sum(axis=1)
        k=int(np.argmin(neg*pos+neg))
        h=sl[k]; row=todo[k].copy()
        I=np.flatnonzero(h>0); J=np.flatnonzero(h<0)
        S=np.array(active)@G.T
        # Every processed halfspace contains this cone. A pair spans a
        # two-face precisely when its common tight constraints contain no
        # other extreme ray. Redundant processed inequalities do no harm.
        inc=[pack(z) for z in S==0]
        tight=[pack(z) for z in S.T==0]
        new=[]
        for i0 in I:
            if time.monotonic()>deadline: raise Limit(("ray time",len(G),len(todo)))
            i=int(i0)
            for j0 in J:
                j=int(j0)
                shared=tight[i]&tight[j]
                if shared.bit_count()<d-2: continue
                pair=(1<<i)|(1<<j); meet=(1<<len(G))-1
                for a in bits(shared):
                    meet &= inc[a]
                    if meet==pair: break
                if meet!=pair: continue
                # Check the arithmetic range before crossing two integer rays.
                assert max(int(G[i].max()),int(G[j].max()))*(abs(int(h[i]))+abs(int(h[j])))<2**62
                v=h[i]*G[j]-h[j]*G[i]
                new.append(v//np.gcd.reduce(v))
        G=np.vstack([G[h>=0]]+([np.array(new)] if new else []))
        assert len(set(map(tuple,G)))==len(G)
        active.append(row)
        todo=np.delete(todo,k,axis=0)
        if len(G)>5000: raise Limit(("ray budget",len(G),len(todo)))
    assert np.all(F@G.T>=0)
    return G

def bareiss(a):
    A=[list(map(int,r)) for r in a]; prev=1; sign=1
    for j in range(len(A)-1):
        if not A[j][j]:
            k=next((k for k in range(j+1,len(A)) if A[k][j]),None)
            if k is None: return 0
            A[k],A[j]=A[j],A[k]; sign=-sign
        piv=A[j][j]
        for k in range(j+1,len(A)):
            u=A[k][j]
            for t in range(j+1,len(A)):
                A[k][t]=(A[k][t]*piv-u*A[j][t])//prev
        prev=piv
    return sign*A[-1][-1]

def test(p,seconds):
    deadline=time.monotonic()+seconds
    cols=np.array([7*k+j for k,m in enumerate(p) for j in range(7) if m>>j&1])
    d=len(cols); w=cols%7+1
    F=H[:,cols]
    ac=np.array([u+v for m in p for u,v in zip(B[m],B[m][1:])])
    assert (F@ac).min()>0
    F=np.vstack((F,np.eye(d,dtype=np.int64)))
    try: G=rays(F,deadline)
    except Limit as e:
        print(p,"closed cone incomplete",e,flush=True); return
    # Primitive vectors in the TRUE index-eight trace lattice.
    G*=np.array([8//gcd(8,int(w@v)) for v in G])[:,None]
    j=next(j for j in range(d) if w[j]%2)
    wn=(w*pow(int(w[j]),-1,8))%8
    Z=G.copy(); Z[:,j]=(G@wn)//8
    assert np.all(G@wn%8==0)
    print(p,"COMPLETE extreme rays",len(G),"max primitive gap sum",int(G.sum(axis=1).max()),
          "ray support histogram",sorted(Counter(np.count_nonzero(G,axis=1)).items()),flush=True)
    # Pulling triangulation by the exact incidence lattice. Use only
    # inclusion-maximal proper facet intersections at each recursion.
    faces=set(pack(x) for x in F@G.T==0)
    allr=(1<<len(G))-1
    def maximal(seq):
        out=[]
        for f in sorted(set(seq),key=int.bit_count,reverse=True):
            if f and not any(f&g==f for g in out): out.append(f)
        return out
    facets=maximal(f for f in faces if f!=allr)
    usage=Counter(); samples=[]; ns=volume=0; exhausted=True
    def simplices(face,dim,extensions):
        if time.monotonic()>deadline: raise Limit("triangulation time")
        if face.bit_count()==dim:
            yield extensions+tuple(bits(face)); return
        fs=maximal((face&f) for f in facets if face&f!=face)
        v=max(bits(face),key=lambda j:sum((f>>j)&1 for f in fs))
        for f in fs:
            if not (f>>v)&1: yield from simplices(f,dim-1,extensions+(v,))
    try:
        for simplex in simplices(allr,d,()):
            if ns>=40000: raise Limit("simplex budget")
            vol=abs(bareiss(Z[list(simplex)])); assert vol>=1
            ns+=1; volume+=vol; usage[vol]+=1
            if len(samples)<2: samples.append((simplex,vol))
    except Limit as ex: exhausted=False
    print(p,"facets",len(facets),"triangulation",("COMPLETE" if exhausted else "partial"),
          "simplices",ns,"parallelepiped lattice points",volume,"det range",
          (min(usage),max(usage)) if usage else None,"first simplices",samples,flush=True)

# The six lowest-gap orbits provide tractability controls, not proposed
# identities for the two unlabelled survivors. Include higher-gap pilots.
small=[p for p in pats if sum(m.bit_count() for m in p)==9]
for p in small+[(69,77,91),(35,78,107),(71,77,79)]:
    if time.monotonic()-start>235: break
    test(p,17 if p in small else 32)
print("elapsed",round(time.monotonic()-start,1))
```
