```python
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

# Backward signed evaluations with the remaining numbers of BOTH block
# types fixed. On the top b+c layer the two transfers commute exactly;
# no minimization error is incurred there. For a failed lower bound, fix
# a short prefix and test its whole state against the same backward bound.
def screen(d,e,block_counts,seconds):
    start=monotonic()
    H=2*d+2*e
    S=[(h,b) for h in range(H+1) for b in range(h+1)]
    idx={v:i for i,v in enumerate(S)}
    K=len(S)
    zero_state=np.zeros(K,dtype=object)
    zero_state[0]=1

    @lru_cache(None)
    def maps(n,r):
        # Sparse positive map on reachable states, with the factor 2
        # retained for a doubleton. Use columns grouped by exponent shift.
        def transitions(h,b,r,n):
            c=h-b
            one=[(h,b-1,b),(h,b+1,c),(h+1,b+1,1),(h+2,b+1,n-h)]
            if r==1:
                return one
            out=[(h,b,h),(h+1,b,1),(h+2,b+2,n-b+1),(h+2,b,n-c)]
            for j,k,m in one:
                if m and j<=H:
                    out.extend((u,v,m*z) for u,v,z in transitions(j,k,1,n+1))
            return out
        groups={}
        for i,(h,b) in enumerate(S):
            if h>n or b%2!=n%2:
                continue
            terms={}
            for j,k,m in transitions(h,b,r,n):
                if m and j<=H:
                    assert 0<=k<=j and m>0
                    terms[j,k]=terms.get((j,k),0)+m
            for (j,k),m in terms.items():
                groups.setdefault((j-h,k-b),[]).append((i,idx[j,k],m))
        return [(np.array(x),np.array(y),np.array(m,dtype=object))
                for g in groups.values() for x,y,m in [zip(*g)]]

    def forward(n,F,r):
        G=np.zeros(K,dtype=object)
        for x,y,m in maps(n,r):
            G[y]+=m*F[x]
        return G

    def backward(n,V,r):
        G=np.zeros_like(V)
        for x,y,m in maps(n,r):
            G[x]+=m[:,None]*V[y]
        return G

    def rows(F):
        return [tuple(F[idx[q,b]] for b in range(e,q+1,2)) for q in (H,H-1)]

    t=sp.Symbol("t")
    def separators(a,b):
        regimes=[(1,)*a+(2,)*b,(2,)*b+(1,)*a]
        allrows=[]
        for w in regimes:
            n,F=0,zero_state
            for r in w:
                F=forward(n,F,r)
                n+=r
            allrows.append(rows(F))
        # Rational isolation of actual extrema-word rows, used only to
        # propose points. The signs for each entire box are proved below.
        bands={}
        for pair in allrows:
            for z,f in enumerate(pair):
                assert f[0]>0 and f[-1]>0
                p=sp.Poly.from_list(f[::-1],t,domain=sp.ZZ)
                rs=p.intervals(eps=sp.Rational(1,10**7))
                assert len(rs)==p.degree() and all(m==1 for ab,m in rs)
                for j,((l,h),_) in enumerate(rs):
                    L,U=bands.get((z,j),(l,h))
                    bands[z,j]=min(L,l),max(U,h)
        order=sorted(bands,key=lambda i:bands[i][0])
        if not all(i[0]!=j[0] and bands[i][1]<bands[j][0]
                   for i,j in zip(order,order[1:])):
            return None
        cols=[]
        for i,j in zip(order,order[1:]):
            l,h=bands[i][1],bands[j][0]
            lo,hi=(2*l+h)/3,(l+2*h)/3
            den=1
            while int(sp.floor(lo*den))+1>=hi*den:
                den+=1
            num=int(sp.floor(lo*den))+1
            for z,q in enumerate((H,H-1)):
                D=(q-e)//2
                f=allrows[0][z]
                v=sum(m*num**k*den**(D-k) for k,m in enumerate(f))
                assert v
                cols.append((q,num,den,1 if v>0 else -1,D))
        return cols

    def certify(a,b,prefix_cap):
        N=a+2*b
        cols=separators(a,b)
        if cols is None:
            return False,0,0,"overlap of reference root bands"
        V=np.zeros((K,len(cols)),dtype=object)
        for j,(q,x,y,sg,D) in enumerate(cols):
            for k in range(e,q+1,2):
                v=k//2
                V[idx[q,k],j]=sg*x**v*y**(D-v)
        layers={}
        keep={}
        for u in range(a+1):
            new={}
            for v in range(b+1):
                n=N-u-2*v
                if u==v==0:
                    W=V
                else:
                    P=backward(n,layers[v],1) if u else None
                    Q=backward(n,new[v-1],2) if v else None
                    W=Q if P is None else P if Q is None else np.minimum(P,Q)
                new[v]=W
                if a+b-u-v<=prefix_cap:
                    keep[u,v]=W
            layers=new
        depth=leaves=0
        def walk(u,v,F,k):
            nonlocal depth,leaves
            depth=max(depth,k)
            if min(F@keep[u,v])>0:
                leaves+=1
                return True
            if k>=prefix_cap or u+v==0:
                return False
            n=N-u-2*v
            return ((not u or walk(u-1,v,forward(n,F,1),k+1))
                    and (not v or walk(u,v-1,forward(n,F,2),k+1)))
        ok=walk(a,b,zero_state,0)
        return ok,depth,leaves,"" if ok else "signed lower bound inconclusive"

    words=classes=boxes=maxdepth=0
    failed=[]
    for B in block_counts:
        good=bad=0
        for b in range(B+1):
            if (B+b)%2!=e:
                continue
            if monotonic()-start>seconds:
                print("budget d,e,B,b",d,e,B,b,flush=True)
                print("covered words/classes/prefix boxes/depth",
                      words,classes,boxes,maxdepth,"inconclusive",failed[:8],flush=True)
                return
            a=B-b
            ok,depth,leaves,why=certify(a,b,min(10,B))
            if ok:
                good+=1
                words+=comb(B,b)
                classes+=1
                boxes+=leaves
                maxdepth=max(maxdepth,depth)
            else:
                bad+=1
                failed.append((B,b,depth,why))
        print("d,e,B,certified count classes,inconclusive:",d,e,B,good,bad,
              "max prefix",maxdepth,flush=True)
    print("covered words/classes/prefix boxes/depth:",words,classes,boxes,maxdepth,
          "inconclusive total",len(failed),"examples",failed[:8],flush=True)

for args in ((4,1,range(25,32),95),(5,0,range(24,35),80),
             (5,1,(20,24,28,32,36,40,44,47),85)):
    screen(*args)
```
