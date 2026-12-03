```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="a11_ptolemy_"))
print("workspace", work, flush=True)
src = r'''
from itertools import product
from functools import cache
from collections import Counter
from math import comb, gcd, prod
W = 512
B = 1 << W
MASK = B-1
U = [1 << (10*i) for i in range(5)]
ONE = {0:1}

@cache
def triang(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))
TS=triang(0,7)
assert len(set(TS))==len(TS)==132

def mul(P,Q):
    if P==ONE: return Q
    if Q==ONE: return P
    R={}
    for i,a in P.items():
        for j,b in Q.items():
            t=i+j
            R[t]=R.get(t,0)+a*b
    return R

def power(P,n):
    if n==0: return ONE
    if n==1: return P
    S=power(P,n//2)
    S=mul(S,S)
    return mul(S,P) if n%2 else S

@cache
def arcset(t):
    T=TS[t]
    @cache
    def arc(a,b):
        if b==a+1: return ONE
        if (a,b)==(0,7): return {0:B}
        if (a,b) in T: return {U[T.index((a,b))]:1}
        for s,(u,v) in enumerate(T):
            if a<u<b<v or u<a<v<b:
                i,j,k,l=sorted((a,b,u,v))
                X=mul(arc(i,j),arc(k,l))
                Y=mul(arc(i,l),arc(j,k))
                return {d-U[s]:X.get(d,0)+Y.get(d,0) for d in X.keys()|Y.keys()}
        raise ValueError((T,a,b))
    return arc

@cache
def coeffs(v):
    c=[]
    while v:
        c.append(v&MASK)
        v >>= W
    return tuple(c)

def decode(d):
    x=[]
    for _ in U:
        a=(d+512)%1024-512
        x.append(a)
        d=(d-a)//1024
    assert not d
    return tuple(x)

@cache
def axis(m):
    return tuple(product(*(range(n+1) for n in m)))

@cache
def normalize(v):
    shift=min(((x&-x).bit_length()-1)//W for x in v if x)
    a=tuple(x>>(W*shift) for x in v)
    g=0
    for p in a:
        for c in coeffs(p):
            g=gcd(c,g)
            if g==1: break
        if g==1: break
    return tuple(x//g for x in a), shift, g

def types(m,locals_,seeds=range(132)):
    # A type is a whole vector of allocation polynomials, with just ONE
    # common z shift and ONE common integer content removed.
    K=axis(m)
    freq=Counter()
    witness={}
    for t in seeds:
        arc=arcset(t)
        pw={}
        def p(a,b,n):
            key=(a,b,n)
            if key not in pw: pw[key]=power(arc(a,b),n)
            return pw[key]
        options=[[mul(p(0,i,k),p(i,7,n-k)) for k in range(n+1)]
                 for i,n in zip((1,3,5),m)]
        subtotal=[]
        for k in K:
            P=ONE
            for table,h in zip(options,k): P=mul(P,table[h])
            subtotal.append(P)
        for loc in locals_:
            H=ONE
            for i,n in zip((1,3,5),loc): H=mul(H,p(i,i+2,n))
            rows={}
            for s,P in enumerate(subtotal):
                for a,c in mul(P,H).items():
                    if a not in rows: rows[a]=[0]*len(K)
                    rows[a][s]=c
            for a,r in rows.items():
                v,sh,g=normalize(tuple(r))
                if v not in freq: witness[v]=(t,loc,decode(a),sh,g)
                freq[v]+=1
    return freq,witness

def join(m,F,H):
    K=axis(m)
    wt=[prod(comb(n,j) for n,j in zip(m,k)) for k in K]
    groups={}
    for v,n in H.items():
        V=v[::-1]
        mask=sum(1<<i for i,p in enumerate(V) if p)
        groups.setdefault(mask,[]).append((V,n))
    counts=Counter()
    best=None
    for u,num in F.items():
        I=[(i,x*wt[i]) for i,x in enumerate(u) if x]
        mask=sum(1<<i for i,x in I)
        for s,grp in groups.items():
            if not s&mask: continue
            J=[(i,x) for i,x in I if (s>>i)&1]
            for V,n in grp:
                v=V[::-1]
                row=sum(x*V[i] for i,x in J)
                r=coeffs(row)
                lo=next(i for i,c in enumerate(r) if c)
                r=r[lo:]
                rep=n*num
                counts['rows']+=rep
                counts['type_pairs']+=1
                counts['mixed']+=rep*(len(J)>1)
                counts['triples']+=rep*max(0,len(r)-2)
                counts['max_length']=max(counts['max_length'],len(r))
                if min(r)==0 or any(b*b<a*c for a,b,c in zip(r,r[1:],r[2:])):
                    return counts,('BAD',u,v,lo,r)
                if len(J)>1:
                    for j,(a,b,c) in enumerate(zip(r,r[1:],r[2:]),1):
                        if best is None or b*b*best[1]<a*c*best[0]:
                            best=(b*b,a*c,u,v,lo,j,r)
    return counts,best

def describe(m,res,w1,w2):
    if not res: return
    if res[0]=='BAD': _,u,v,lo,r=res
    else: _,_,u,v,lo,j,r=res
    a,b=w1[u],w2[v]
    scale=a[4]*b[4]
    print("left",TS[a[0]],a,"right(reflected)",TS[b[0]],b)
    print("full q_min",lo+a[3]+b[3]-sum(m),"row",tuple(scale*x for x in r))
    for k,x,y in zip(axis(m),u,v[::-1]):
        if x and y:
            c=prod(comb(n,h) for n,h in zip(m,k))
            print("allocation",k,"unshifted normalized contribution",coeffs(x*y*c))
'''
(work/"bridge.py").write_text(src)
sys.path.insert(0,str(work))
from bridge import *
m=(1,1,1)
F,w=types(m,[(0,0,0)])
print("no locals: half rows, types",sum(F.values()),len(F),flush=True)
stats,r=join(m,F,F)
print(stats)
describe(m,r,w,w)
```
