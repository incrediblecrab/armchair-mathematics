```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, product
from math import prod
import numpy as np
import sympy as sp

def edge(a, b):
    return min(a, b), max(a, b)

T = [edge((a+s)%15, (b+s)%15) for s in (0,5,10)
     for a,b in ((0,5),(0,2),(2,5),(2,4))]
idx = {e:i for i,e in enumerate(T)}
boundary = {edge(i,(i+1)%15) for i in range(15)}
B = np.zeros((12,12), dtype=np.int64)
for a,b,c in combinations(range(15),3):
    sides = [edge(a,b), edge(b,c), edge(c,a)]
    if all(e in idx or e in boundary for e in sides):
        for e,f in zip(sides,sides[1:]+sides[:1]):
            if e in idx and f in idx:
                i,j = idx[e],idx[f]
                B[i,j] += 1
                B[j,i] -= 1
V = np.array(sp.Matrix(B).inv()).astype(np.int64)
assert np.array_equal(B@V, np.eye(12, dtype=np.int64))
S = [0,4,8]
dirs = [j for j in range(12) if int(V[S,j].sum())%2]
print("seed", T, "parity-changing directions", [T[j] for j in dirs], flush=True)

zero = (0,)*12
def crosses(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

@cache
def p(e):
    if e in boundary:
        return {zero:1}
    if e in idx:
        return {tuple(int(k==idx[e]) for k in range(12)):1}
    a,b=e
    answers=[]
    for f in T:
        if not crosses(e,f):
            continue
        c,d=f
        out=Counter()
        for g,k in [(edge(a,c),edge(b,d)),(edge(a,d),edge(b,c))]:
            for x,m in p(g).items():
                for y,n in p(k).items():
                    u=tuple(x[i]+y[i]-int(i==idx[f]) for i in range(12))
                    out[u]+=m*n
        answers.append(out)
    assert answers and all(v==answers[0] for v in answers)
    return answers[0]

vertices=[1,3,6,8,11,13]
F=[edge(a,b) for a,b in zip(vertices,vertices[1:]+vertices[:1])] + [(1,8)]
terms=[]; origins=[]; caps=[]; refpar=[]
for e in F:
    P=p(e)
    X=np.array(list(P),dtype=np.int64)@V.T
    origin=X.min(axis=0)
    X=X-origin
    cap=X.max(axis=0)
    ref=min(tuple(x) for x in X)
    r=sum(int(ref[i]) for i in S)%2
    table=[(x,int(c),(int(x[S].sum())-r)%2) for x,c in zip(X,P.values())]
    origins.append(origin); caps.append(cap); refpar.append(r); terms.append(table)
    print("factor", e, "height origin",origin.tolist(),"parity masses",
          [sum(c for x,c,k in table if k==s) for s in (0,1)],
          "height masks:coeff",[(sum(int(t)<<i for i,t in enumerate(x)),c) for x,c,k in table])
    assert np.all(cap<=1)

for name,ids in [("H",list(range(6))),("H*18",[*range(6),6]),
                 ("H*18^2",[*range(6),6,6]),("H*18*13",[*range(6),6,0])]:
    origin=sum(origins[i] for i in ids)
    cap=sum(caps[i] for i in ids)
    shape=tuple(int(c+1) for c in cap)
    stride=np.array([prod(shape[k+1:]) for k in range(12)],dtype=np.int64)
    encoded=[[(int(x@stride),c,k) for x,c,k in terms[i]] for i in ids]
    N=len(ids)
    sizes=[len(z) for z in encoded]
    def cost(mask):
        a=prod(sizes[i] for i in range(N) if mask>>i&1)
        b=prod(sizes[i] for i in range(N) if not(mask>>i&1))
        return max(a,b),abs(a-b)
    mask=min(range(1,(1<<N)-1,2),key=cost)
    A=tuple(i for i in range(N) if mask>>i&1)
    C=tuple(i for i in range(N) if not(mask>>i&1))
    @cache
    def half(pos,pat):
        D={0:1}
        for i,s in zip(pos,pat):
            E=defaultdict(int)
            for x,m in D.items():
                for y,n,k in encoded[i]:
                    if s==-1 or k==s:
                        E[x+y]+=m*n
            D=dict(E)
        return D
    def gethalf(pos,sig):
        return half(pos,tuple(sig[i] for i in pos))
    free=(-1,)*N
    P,Q=gethalf(A,free),gethalf(C,free)
    if len(P)>len(Q):
        A,C=C,A
        P,Q=Q,P
    parity_offset=sum(refpar[ids[i]] for i in A)
    Ltab=[(u,w,(sum((u//int(stride[i]))%shape[i] for i in S)-parity_offset)%2)
          for u,w in P.items()]
    active=[i for i,z in enumerate(encoded) if len({k for x,c,k in z})>1]
    totalmass=prod(sum(c for x,c,k in z) for z in encoded)
    assert totalmass==sum(P.values())*sum(Q.values()) < 2**63
    print(name,"half factor positions",A,C,"half sizes",len(P),len(Q),
          "height box",prod(shape),"total mass",totalmass,flush=True)
    seen=set(); repair=[]; tested=[]; bad=[]; bydir=Counter()
    for bits in product((0,1),repeat=len(active)):
        sig=list(free)
        for i,s in zip(active,bits):
            sig[i]=s
        U,W=gethalf(A,sig),gethalf(C,sig)
        if len(U)>len(W):
            U,W=W,U
        grid=np.zeros(prod(shape),dtype=np.int32 if totalmass<2**31 else np.int64)
        wk=np.fromiter(W,dtype=np.int64)
        wc=np.fromiter(W.values(),dtype=grid.dtype)
        for u,w in U.items():
            grid[u+wk]+=w*wc
        grid=grid.reshape(shape)
        for j in dirs:
            v=V[:,j]; av=np.abs(v); length=cap+1-2*av
            if np.any(length<=0):
                continue
            def slab(start):
                return tuple(slice(int(s),int(s+l)) for s,l in zip(start,length))
            left=grid[slab(av-v)]; right=grid[slab(av+v)]
            score=np.minimum(left,right)
            while score.size:
                k=int(score.argmax())
                ij=np.unravel_index(k,score.shape)
                if score[ij]==0:
                    break
                score[ij]=0
                h=np.array(ij)+av
                alpha=tuple(map(int,B@(h+origin)))
                key=(j,alpha[:j]+alpha[j+1:])
                if key in seen:
                    continue
                seen.add(key); bydir[T[j]]+=1
                # Both halves are unrestricted here. Their mixed-radix keys
                # add without carries by construction of the total height box.
                row={}
                for t in range(-max(shape),max(shape)+1):
                    g=h+t*v
                    if np.all(g>=0) and np.all(g<=cap):
                        target=int(g@stride)
                        split=[0,0]
                        for u,w,s in Ltab:
                            split[s]+=w*Q.get(target-u,0)
                        row[alpha[j]+t]=tuple(split)
                nz=[q for q,s in row.items() if sum(s)]
                qs=range(min(nz),max(nz)+1)
                vals=[sum(row[q]) for q in qs]
                mid=alpha[j]
                l,d,r=[sum(row[q]) for q in (mid-1,mid,mid+1)]
                assert l>=int(left[ij])>0 and r>=int(right[ij])>0
                cert=(T[j],alpha,tuple(sig),(int(left[ij]),int(right[ij])),
                      min(nz),vals,row[mid])
                repair.append((Fraction(d*d,l*r),d,cert))
                for q in list(qs)[1:-1]:
                    l0,d0,r0=[sum(row[t]) for t in (q-1,q,q+1)]
                    if l0*r0:
                        tested.append(Fraction(d0*d0,l0*r0))
                mode=vals.index(max(vals))
                if (any(b*b<a*c for a,b,c in zip(vals,vals[1:],vals[2:]))
                    or any(a>b for a,b in zip(vals[:mode],vals[1:mode+1]))
                    or any(a<b for a,b in zip(vals[mode:],vals[mode+1:]))):
                    bad.append(cert)
                break
            if len(seen)==16:
                break
        del grid
        if len(seen)==16:
            break
    print(name,"distinct nominated rows",len(seen),"by direction",dict(bydir),
          "full positive-neighbor tests",len(tested),"minimum ratio",min(tested,default=None),
          "repaired midpoint mass range",(min(x[1] for x in repair),max(x[1] for x in repair)) if repair else None,
          "weakest nominated midpoint",min(repair,key=lambda x:x[0]) if repair else None,
          "failures",bad,flush=True)
    half.cache_clear()
```
