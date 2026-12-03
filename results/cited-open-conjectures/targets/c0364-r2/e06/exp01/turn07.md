```python
from itertools import combinations as C, product
from functools import lru_cache
from collections import Counter, deque
import numpy as np, time

def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    pos={p:k for k,p in enumerate(cells)}
    edges=[(pos.get((i-1,j),-1),pos.get((i,j+1),-1)) for i,j in cells]
    u=[0]*len(b); w=[-1]*(len(cells)+1)
    def dfs(k,lim):
        if k==len(cells): return 1
        up,rt=edges[k]; n=0
        for v in range(w[up]+1,w[rt]+1 if rt>=0 else len(b)):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; w[k]=v; n+=dfs(k+1,lim-n); u[v]-=1
            if n==lim: break
        return n
    return dfs(0,cap)

H=[]
for r in range(1,7):
    sub=list(C(range(7),r))
    sh={u:tuple((v-i) for i,v in reversed(list(enumerate(u)))) for u in sub}
    val={u:tuple(7*sum(v<j for v in u)-r*j for j in range(1,7)) for u in sub}
    H.append(np.array([val[i]+val[j]+val[tuple(6-v for v in h[::-1])] for i in sub for j in sub for h in sub
                       if sum(sh[h])==sum(sh[i])+sum(sh[j]) and lr(sh[i],sh[j],sh[h],2)==1]))
def setup(t):
    ids=np.array([i for i in range(18) if t[i//6]>>(i%6)&1]); k=len(ids); forms=[]
    for hh in H:
        A=hh[:,ids]
        if np.any(~A.any(axis=1)): return ids,None
        A=np.unique(A[np.any(A<0,axis=1)],axis=0)
        A=A[np.argsort(A.sum(axis=1),kind="stable")]
        keep=np.empty_like(A); m=0
        for row in A:
            if m and np.any(np.all(keep[:m]<=row,axis=1)): continue
            keep[m]=row; m+=1
        forms.extend(keep[:m])
    F=np.array(forms); F=np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)
    return ids,np.vstack((np.eye(k,dtype=int),F[np.argsort(F.sum(axis=1),kind="stable")]))
def indices(b):
    while b:
        m=b&-b; yield m.bit_length()-1; b-=m
def rays(F):
    k=F.shape[1]; V=np.eye(k,dtype=np.int64); M=[(1<<k)-1-(1<<j) for j in range(k)]
    for j in range(k,len(F)):
        h=V@F[j]; pos=np.flatnonzero(h>0).tolist(); neg=np.flatnonzero(h<0).tolist()
        zeros=np.flatnonzero(h==0).tolist()
        if not neg:
            for a in zeros: M[a]|=1<<j
            continue
        occ=[0]*j
        for a,z in enumerate(M):
            for f in indices(z): occ[f]|=1<<a
        new=[]; nz=[]; seen={}
        for a in pos:
            for b in neg:
                z=M[a]&M[b]
                if z.bit_count()<k-2: continue
                if z not in seen:
                    g=(1<<len(M))-1
                    for f in indices(z):
                        g &= occ[f]
                        if g.bit_count()==2: break
                    seen[z]=g.bit_count()==2
                if not seen[z]: continue
                v=V[b]*int(h[a])-V[a]*int(h[b]); v//=np.gcd.reduce(v)
                new.append(v); nz.append(z|(1<<j))
        for a in zeros: M[a]|=1<<j
        V=np.array([V[a] for a in pos+zeros]+new,dtype=np.int64).reshape(-1,k)
        M=[M[a] for a in pos+zeros]+nz
        if not len(V): break
        assert np.max(V)<10**6
    return V
def maximal(sets):
    out=[]
    for z in sorted(set(sets),key=int.bit_count,reverse=True):
        if z and not any((y&z)==z for y in out): out.append(z)
    return out
def triang(V,F):
    k=V.shape[1]
    Z=maximal(sum(1<<int(i) for i in np.flatnonzero(row==0)) for row in F@V.T)
    @lru_cache(None)
    def children(R):
        return maximal((z&R) for z in Z if not z&(R&-R))
    def pull(R,d,prefix):
        if R.bit_count()==d:
            yield prefix+tuple(indices(R)); return
        a=R&-R
        for f in children(R):
            assert f.bit_count()>=d-1
            yield from pull(f,d-1,prefix+(a.bit_length()-1,))
    return len(Z),pull((1<<len(V))-1,k,())

def abc(ids,g):
    v=[0]*18
    for j,x in zip(ids,g): v[j]=int(x)
    a,b,c=[tuple(sum(v[i+j:i+6]) for j in range(7)) for i in (0,6,12)]
    q,r=divmod(sum(a+b+c),7)
    assert r==0
    return a,b,tuple(q-x for x in c[::-1])
def check(t):
    start=time.monotonic(); ids,F=setup(t); k=len(ids); J=ids%6+1
    if F is None: return print(t,"strictly infeasible: zero Horn row",flush=True)
    V=rays(F)
    if not len(V) or np.any(F@V.sum(axis=0)==0): return print(t,"strictly infeasible",flush=True)
    V*=np.where((V@J)%7==0,1,7)[:,None]
    V=V[np.lexsort((-np.count_nonzero(F@V.T==0,axis=0),V.sum(axis=1)))]
    nf,simplices=triang(V,F)
    # Columns of B generate the trace lattice: x_0 is determined modulo 7.
    B=np.eye(k,dtype=np.int64); B[0,:]=(-pow(int(J[0]),-1,7)*J)%7; B[0,0]=7
    assert np.all(J@B%7==0)
    target=V.sum(axis=0); reps=set(); hist=Counter()
    for simplex in simplices:
        R=V[list(simplex)].T
        # The floating determinant only proposes a denominator; the inverse identity is checked over Z.
        q=abs(round(np.linalg.det(R))); assert 0<q<10**7 and q%7==0
        T=np.rint(q*np.linalg.inv(R)).astype(np.int64)
        assert np.array_equal(T@R,q*np.eye(k,dtype=np.int64))
        # Orient each simplex by target + (eps,eps^2,...), lexicographically.
        signs=T@target
        op=np.array([z>0 if z else row[np.flatnonzero(row)[0]]>0 for z,row in zip(signs,T)])
        gen=sorted({tuple(row) for row in (T@B%q).T if np.any(row)})
        zero=(0,)*k; group={zero}; queue=deque([zero])
        while queue:
            u=queue.popleft()
            for v in gen:
                y=tuple((a+b)%q for a,b in zip(u,v))
                if y not in group: group.add(y); queue.append(y)
        assert len(group)==q//7
        hist[len(group)]+=1
        A=np.array(list(group))
        A+=q*((A==0)&op)
        X=A@R.T
        assert np.all(X%q==0)
        reps.update(map(tuple,(X//q).tolist()))
    seeds=[]; ss=[]; binary=0
    for g in product((0,1),repeat=k):
        if not any(g) or J@g%7: continue
        h=F@g
        if np.all(h>=0) and lr(*abc(ids,g))==4:
            seeds.append(g); ss.append(h); binary+=1
    count=Counter(); largest=None
    for g in sorted(reps,key=lambda v:(sum(v),v)):
        h=F@g
        assert min(h)>0 and J@g%7==0
        cover=next((i for i,s in enumerate(ss) if np.all(h>=s)),None)
        if cover is not None:
            count["binary translation" if cover<binary else "new-seed translation"]+=1
        else:
            x=abc(ids,g); n=lr(*x)
            if n<4:
                print("SMALL",t,g,x,n,flush=True); return
            seeds.append(g); ss.append(h); count["new four-seed"]+=1; largest=g
    print("CERTIFIED",t,"facets",nf,"rays",len(V),"simplex indices",sorted(hist.items()),
          "distinct strict residues",len(reps),"binary seeds",binary,"checks",dict(count),
          "max residue excess",max(map(sum,reps))-k,
          "last direct seed",largest,"seconds",round(time.monotonic()-start,2),flush=True)

for t in [(21,22,27),(21,21,27),(21,21,23),(21,21,30),(21,21,43),(21,21,45),(21,21,46),(21,21,53)]:
    check(t)
```
