```python
from fractions import Fraction
from functools import lru_cache
from math import comb, frexp, ldexp
from time import monotonic
import numpy as np
import sympy as sp

# Search the remaining high-degree slices, including i=0 where a parity
# class can vanish or have a forced zero at t=0. At a fixed N the support
# of each class is independent of the word: every plane shape admits a
# valid labeling, by assigning the multiset in breadth-first order.
@lru_cache(None)
def states(n):
    return tuple((h,b) for h in range(n+1) for b in range(n%2,h+1,2))

@lru_cache(None)
def index(n):
    return {s:i for i,s in enumerate(states(n))}

def one(n,h,b):
    return ((h,b-1,b),(h,b+1,h-b),(h+1,b+1,1),(h+2,b+1,n-h))

@lru_cache(None)
def maps(n,r):
    groups={}
    for i,(h,b) in enumerate(states(n)):
        if r==1:
            raw=one(n,h,b)
        else:
            raw=[(h,b,h),(h+1,b,1),(h+2,b+2,n-b+1),(h+2,b,n-h+b)]
            for j,k,m in one(n,h,b):
                if m:
                    raw.extend((u,v,m*l) for u,v,l in one(n+1,j,k))
        agg={}
        for j,k,m in raw:
            if m:
                assert m>0 and (j,k) in index(n+r)
                agg[j,k]=agg.get((j,k),0)+m
        for (j,k),m in agg.items():
            groups.setdefault((j-h,k-b),[]).append((i,index(n+r)[j,k],m))
    return [(np.array(x),np.array(y),np.array(m,dtype=object))
            for g in groups.values() for x,y,m in [zip(*g)]]

def forward(n,F,r):
    G=np.zeros(len(states(n+r)),dtype=object)
    for x,y,m in maps(n,r):
        G[y]+=m*F[x]
    return G

def back(n,V,r):
    G=np.zeros((len(states(n)),V.shape[1]),dtype=object)
    for x,y,m in maps(n,r):
        G[x]+=m[:,None]*V[y]
    return G

@lru_cache(1200)
def reference(a,b,rev):
    if not a+b:
        return np.array([1],dtype=object)
    r=(1 if a else 2) if rev else (2 if b else 1)
    return forward(a+2*b-r,reference(a-int(r==1),b-int(r==2),rev),r)

def rows(N,d,F):
    e=N%2
    return tuple(tuple(F[index(N)[q,b]] for b in range(e,q+1,2)) if q<=N else ()
                 for q in (2*d+2*e,2*d+2*e-1))

def dyadic(x):
    m,k=frexp(float(x))
    return Fraction(ldexp(round(m*4096),k-12))

t=sp.Symbol("t")
def exact_pair(N,d,w,R):
    fs=[sp.Poly.from_list(list(f[::-1]) or [0],t,domain=sp.QQ) for f in R]
    full=fs[0]+fs[1]
    if full.is_zero:
        return True
    nr=sum(m*g.count_roots(-sp.oo,sp.oo) for g,m in full.sqf_list()[1])
    if nr!=full.degree():
        raise AssertionError(("FULL COUNTEREXAMPLE",w,N//2-d,R,full.all_coeffs(),nr,full.degree()))
    nz=[f for f in fs if not f.is_zero]
    roots=[[] for _ in nz]
    for j,(_,owners) in enumerate(sp.intervals(nz,strict=True)):
        for k,m in owners.items():
            roots[k].extend([j]*m)
    ok=all(len(rr)==f.degree() for rr,f in zip(roots,nz))
    if len(roots)==2:
        def alt(a,b):
            return (len(a)-len(b) in (0,1) and all(x<=y for x,y in zip(a,b))
                    and all(y<=x for y,x in zip(b,a[1:])))
        ok=ok and (alt(*roots) or alt(*roots[::-1]))
    if not ok:
        raise AssertionError(("ACTUAL PAIR FAILURE",w,N//2-d,R,roots,"full count",nr,full.degree()))
    return True

def probes(N,d,samples):
    # All floating point operations only propose separating rational numbers.
    # An inaccurate proposal can cause an inconclusive box, never acceptance.
    e=N%2
    bands={}
    support=[]
    for z in range(2):
        f=samples[0][z]
        nonzero=[j for j,c in enumerate(f) if c]
        if not nonzero:
            support.append(None)
            continue
        v,D=nonzero[0],nonzero[-1]
        support.append((v,D))
        for R in samples:
            f=R[z][v:D+1]
            den=max(f)
            rr=np.roots([c/den for c in f[::-1]])
            if any(u.real>=0 or abs(u.imag)>1e-7*abs(u.real) for u in rr):
                return None
            for j,x in enumerate(sorted(u.real for u in rr)):
                l,h=bands.get((z,j),(x,x))
                bands[z,j]=min(l,x),max(h,x)
    order=sorted(bands,key=lambda i:bands[i][0])
    if all(s is not None for s in support):
        owners=[i[0] for i in order]+[z for z,s in enumerate(support) for _ in range(s[0])]
        if any(a==b for a,b in zip(owners,owners[1:])):
            return None
    cols=[]
    seen=[0,0]
    prev=None
    for i,j in zip(order,order[1:]):
        l,h=bands[i][1],bands[j][0]
        if not l<h:
            return None
        p=dyadic(-np.sqrt((-l)*(-h)))
        if not p<0 or (prev is not None and not prev<p):
            return None
        prev=p
        seen[i[0]]+=1
        for z,s in enumerate(support):
            if s is not None and s[1]>s[0]:
                v,D=s
                cols.append((2*d+2*e-z,p,(-1)**(D-seen[z]),D,v))
    return cols

def fixed_counts(N,a,b,ds,deadline):
    # Prefix of the word is fixed only if the countwise sign bounds need it.
    res={}
    trials=leaves=worst=0
    def visit(n,F,A,B,prefix,wanted):
        nonlocal trials,leaves,worst
        if monotonic()>deadline:
            raise TimeoutError
        if not wanted:
            return
        if A*B==0:
            w=prefix+(1,)*A+(2,)*B
            for r in w[len(prefix):]:
                F=forward(n,F,r)
                n+=r
            for d in wanted:
                exact_pair(N,d,w,rows(N,d,F))
                res[d]=res.get(d,0)+1
            leaves+=1
            return
        samples=[]
        for rev in (0,1):
            if n==0:
                J=reference(A,B,rev)
            else:
                J=F
                nn=n
                for r in ((2,)*B+(1,)*A if rev else (1,)*A+(2,)*B):
                    J=forward(nn,J,r)
                    nn+=r
            samples.append(J)
        cols=[]
        offsets={}
        for d in wanted:
            c=probes(N,d,[rows(N,d,J) for J in samples])
            if c is not None:
                offsets[d]=(len(cols),len(cols)+len(c))
                cols.extend(c)
        good=set()
        if cols:
            V=np.zeros((len(states(N)),len(cols)),dtype=object)
            for j,(q,p,sg,D,v) in enumerate(cols):
                x,y=p.numerator,p.denominator
                for k in range(v,D+1):
                    V[index(N)[q,2*k+N%2],j]=sg*x**(k-v)*y**(D-k)*(-1)**v
            prev={}
            for u in range(A+1):
                cur={}
                for v in range(B+1):
                    nn=N-u-2*v
                    if u==v==0:
                        W=V
                    else:
                        P=back(nn,prev[v],1) if u else None
                        Q=back(nn,cur[v-1],2) if v else None
                        W=Q if P is None else P if Q is None else np.minimum(P,Q)
                    cur[v]=W
                prev=cur
            lower=F@prev[B]
            good={d for d,(l,h) in offsets.items() if all(lower[l:h]>0)}
        else:
            good=set(offsets)
        trials+=1
        if good:
            leaves+=1
            for d in good:
                res[d]=res.get(d,0)+comb(A+B,B)
        rest=[d for d in wanted if d not in good]
        if rest:
            worst=max(worst,len(prefix)+1)
            visit(n+1,forward(n,F,1),A-1,B,prefix+(1,),rest)
            visit(n+2,forward(n,F,2),A,B-1,prefix+(2,),rest)
    visit(0,reference(0,0,0),a,b,(),ds)
    assert all(res[d]==comb(a+b,b) for d in ds)
    return trials,leaves,worst

start=monotonic()
pairs=classes=boxes=0
deadline=start+260
for N in range(16,43):
    ds=list(range(7,N//2+1))
    wn=0
    depth=0
    try:
        for b in range(N//2+1):
            a=N-2*b
            _,nboxes,k=fixed_counts(N,a,b,ds,deadline)
            wn+=comb(a+b,b)
            boxes+=nboxes
            depth=max(depth,k)
            pairs+=comb(a+b,b)*len(ds)
            classes+=1
    except TimeoutError:
        print("cutoff at N,doubletons",N,b,"fully covered through N",N-1,flush=True)
        break
    print("N, words, degrees, root-pair/single-row tests, max prefix:",
          N,wn,(ds[0],ds[-1]),wn*len(ds),depth,flush=True)
print("completed (N,#doubletons) classes, covered word-slices, certificate boxes:",
      classes,pairs,boxes,flush=True)
```
