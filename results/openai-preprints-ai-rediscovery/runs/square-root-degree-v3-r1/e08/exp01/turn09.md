```python
from math import comb, gcd, isqrt
from itertools import permutations, product
from functools import reduce
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from scipy.linalg import qr

# Search the D=11 shell lattice INSIDE each of the 68 simultaneous C5,C7
# pin patterns. Fix both ends through layer 2, then only six integer
# quotient coefficients remain. Enforce all free-orbit congruences before
# enumeration, and exact attainable shell counts at every surviving leaf.
D,n=11,28
N=[comb(n,k) for k in range(n+1)]
w=[n+1-2*k for k in range(n+1)]
U=sum(v*abs(a) for v,a in zip(N,w))
T=isqrt(D<<(2*n))+1
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def cd(a,b):return -((-a)//b)
def edges(m):return [(i,j) for j in range(m) for i in range(j)]
def eid(i,j):
    a,b=sorted((i,j))
    return b*(b-1)//2+a
def mask(E):return sum(1<<eid(i,j) for i,j in E)

def inventory():
    gs=[g for g in nx.graph_atlas_g() if len(g)==7]
    par=np.array([mask(g.edges()) for g in gs],np.int32)
    perms=np.array(list(permutations(range(7))),np.int32)
    pe=np.array([[1<<eid(p[i],p[j]) for i,j in edges(7)] for p in perms],np.int32)
    inv=np.argsort(perms,axis=1)
    back=np.zeros((5040,128),np.uint8)
    for s in range(1,128):
        b=s&-s
        back[:,s]=back[:,s-b] | (1<<inv[:,b.bit_length()-1])
    ci=np.full(1<<21,-1,np.int16);pi=np.zeros(1<<21,np.int16)
    stars=np.zeros((len(gs),128),np.uint8);sz=np.zeros(len(gs),np.int32)
    for g,M in enumerate(par):
        images=np.bitwise_or.reduce(pe[:,[i for i in range(21) if M>>i&1]],axis=1,initial=0)
        aut=np.flatnonzero(images==M)
        sz[g]=5040//len(aut)
        ci[images]=g;pi[images]=np.arange(5040,dtype=np.int16)
        stars[g]=back[aut].min(axis=0)
    assert np.all(ci>=0)
    def canon(H):
        H=np.array(H,np.int32)
        key=np.full(len(H),2**30,np.int32)
        for r in range(8):
            def sw(i):return 7 if i==r else r if i==7 else i
            M=np.zeros_like(H)
            for t,(i,j) in enumerate(edges(8)):M|=((H>>t)&1)<<eid(sw(i),sw(j))
            lo,hi=M&((1<<21)-1),M>>21
            g=ci[lo].astype(np.int32)
            key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
        return key
    H=((np.arange(128,dtype=np.int32)[None,:]<<21)|par[:,None]).ravel()
    keys,idx=np.unique(canon(H),return_inverse=True)
    sizes=np.zeros(len(keys),np.int64)
    np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    reps=par[keys//128]|((keys%128)<<21)
    return canon,{int(k):(int(h).bit_count(),int(v)) for k,h,v in zip(keys,reps,sizes)}

canon,inv=inventory()
def unions(v):
    return [sum(x for j,x in enumerate(v) if a>>j&1) for a in range(1<<len(v))]
ids={}
for p in (5,7):
    big=[mask({tuple(sorted((i,(i+d)%p))) for i in range(p)}) for d in range(1,(p+1)//2)]
    big += [mask([(i,v) for i in range(p)]) for v in range(p,8)]
    small=[1<<eid(i+p,j+p) for i,j in edges(8-p)]
    ids[p]=[list(map(int,canon([f|t for t in unions(big)]))) for f in unions(small)]
pin=sorted({k for rows in ids.values() for row in rows for k in row})
assert len(pin)==64
ids={p:[[pin.index(k) for k in row] for row in rows] for p,rows in ids.items()}
def mob(x):
    v=list(x)
    for j in range((len(x)-1).bit_length()):
        for i in range(len(x)):
            if i>>j&1:v[i]-=v[i^(1<<j)]
    return v
def patterns(p):
    rows=ids[p]
    def local(s):
        row=rows[(1<<s)-1];lo=[i for i in range(len(row)) if p*i.bit_count()<=D]
        keys=sorted({row[i] for i in lo})
        d=sum(1<<k for k in set(row));out=[]
        for flags in product(range(2),repeat=len(keys)):
            dic=dict(zip(keys,flags))
            a=mob([dic[row[i]] if i in lo else 0 for i in range(len(row))])
            v=[sum(a[t] for t in lo if t&i==t)%p for i in range(len(row))]
            if max(v)>1:continue
            val=sum(1<<k for k in set(row) if v[row.index(k)])
            if any(val>>k&1!=b for k,b in zip(row,v)):continue
            out.append((d,val))
        return out
    def rec(s,d,val):
        if (1<<s)>len(rows):
            yield d,val
            return
        for e,y in options[s]:
            if (val^y)&d&e:continue
            z=val|y;F=(1<<s)-1
            mixed=[t for t in range(len(rows[0])) if p*t.bit_count()<=D<p*t.bit_count()+s]
            if mixed:
                a=[mob([z>>k&1 for k in rows[f]]) for f in range(F+1)]
                if any(sum((-1)**(s-f.bit_count())*a[f][t]
                           for f in range(F+1))%p for t in mixed):continue
            yield from rec(s+1,d|e,z)
    options=[local(s) for s in range(len(rows).bit_length())]
    return list(rec(0,0,0))
pat=sorted({a|b for d,a in patterns(5) for e,b in patterns(7) if not ((a^b)&d&e)})
assert len(pat)==68
free=[Counter() for _ in N];allhist=[Counter() for _ in N]
for key,(k,s) in inv.items():
    allhist[k][s]+=1
    if key not in pin:free[k][s]+=1
G=[reduce(gcd,h.keys()) for h in allhist]
gg=[reduce(gcd,h.keys(),0) or 1 for h in free]
dom=[];caps=[]
for k,c in enumerate(free):
    bits=1
    for v,m in c.items():
        step=1
        while m:
            h=min(m,step);bits|=bits<<(h*(v//gg[k]))
            m-=h;step*=2
    arr=np.unpackbits(np.frombuffer(bits.to_bytes((bits.bit_length()+7)//8,"little"),
                                    dtype=np.uint8),bitorder="little")[:bits.bit_length()]
    dom.append(arr);caps.append((len(arr)-1)*gg[k])

# For h(z)=L(z)/(1+z)^(n-D), the Newton totals are sums of
# h_i (-1)^(j-i) binom(D-i,j-i). The last non-modular column is the gain moment.
rows=[[C(n-D,k-i) for k in range(n+1)]+[1+D-2*i]+
      [(-1)**(j-i)*C(D-i,j-i) if i<=j else 0 for j in range(D+1)]
      for i in range(D+1)]
m=D-5
P=sp.Matrix(rows[3:D-2])
assert P.rows==m
modcols=[(k,g) for k,g in enumerate(gg) if g>1]+[(n+2+j,G[j]) for j in range(D+1) if G[j]>1]

# Solve all inhomogeneous congruences with a common triangularized kernel.
def eg(a,b):
    if b==0:return a,1,0
    d,u,v=eg(b,a%b)
    return d,v,u-(a//b)*v
V=sp.eye(m);steps=[]
for k,g in modcols:
    col=P[:,k]
    M=[list(map(int,row)) for row in V.tolist()]
    c=[int(t)%g for t in V*col]
    for i in range(1,m):
        if not c[i]:continue
        d,u,v=eg(c[0],c[i])
        x,y=M[0],M[i]
        M[0]=[u*a+v*b for a,b in zip(x,y)]
        M[i]=[-(c[i]//d)*a+(c[0]//d)*b for a,b in zip(x,y)]
        c[0],c[i]=d,0
    d=gcd(c[0],g);q=g//d
    u=pow(c[0]//d,-1,q) if q>1 else 0
    steps.append((k,g,d,q,u,M[0][:],[int(a) for a in col]))
    M[0]=[q*a for a in M[0]]
    V=hermite_normal_form(sp.Matrix(M).T).T
assert all(all(int(a)%g==0 for a in V*P[:,k]) for k,g in modcols)
assert all(420%g==0 for k,g in modcols)
low=[max(0,t-(U-T)//(2*a)) if a>0 else 0 for t,a in zip(N,w)]
high=[min(t,(U-T)//(-2*a)) if a<0 else t for t,a in zip(N,w)]
low+=[cd(T+(1<<n),1<<(n-D+1))];high+=[(U+(1<<n))>>(n-D+1)]
wid=[max(1,h-l) for l,h in zip(low,high)]
B=(V*P[:,:n+2])
_,F=(B*sp.diag(*[max(1,(1<<36)//t) for t in wid])).lll_transform()
assert abs(F.det())==1
Z=[[int(x) for x in row] for row in (F*B).tolist()]
norm=np.array(Z,dtype=float)/wid
rng=np.random.default_rng(945)
# A projected strip is a linear combination of shell bounds, annihilating
# the first j basis rows. Floating-point pivoting only picks which ones to use.
cuts=[{} for _ in Z]
def add(mult):
    c=[sum(x*row[k] for k,x in mult) for row in Z]
    j=next((i for i,v in enumerate(c) if v),None)
    if j is None:return
    if c[j]<0:c=[-v for v in c];mult=[(k,-x) for k,x in mult]
    g=reduce(gcd,[x for k,x in mult])
    mult=tuple((k,x//g) for k,x in mult if x)
    c=tuple(v//g for v in c[j:])
    score=sum(abs(x)*wid[k] for k,x in mult)/c[0]
    cuts[j][mult]=(score,c)
for k in range(n+2):add([(k,1)])
for j in range(1,m):
    seen=set()
    for trial in range(65):
        noise=np.ones(n+2) if trial==0 else np.exp(rng.uniform(-2.2,2.2,n+2))
        _,_,perm=qr(norm[:j]*noise,pivoting=True,mode="economic")
        I=tuple(sorted(map(int,perm[:j])))
        if I in seen:continue
        seen.add(I)
        A=sp.Matrix([[row[k] for k in I] for row in Z[:j]]).to_DM()
        if A.det()==0:continue
        invA,den=A.inv_den()
        v=[[int(y) for y in row] for row in invA.to_list()]
        for k in range(n+2):
            if k in I:continue
            mult=list(zip(I,[-sum(v[h][i]*Z[i][k] for i in range(j)) for h in range(j)]))
            mult.append((k,int(den)))
            add(mult)
cuts=[[(a,c) for a,(s,c) in sorted(dd.items(),key=lambda z:z[1][0])[:42]] for dd in cuts]

def cosets():
    for ip,flags in enumerate(pat):
        base=[0]*(n+1)
        for i,key in enumerate(pin):
            k,s=inv[key];base[k]+=s*(flags>>i&1)
        ends=[k for k in range(n+1) if min(k,n-k)<3]
        for choice in product(*[list(map(int,base[k]+gg[k]*np.flatnonzero(dom[k]))) for k in ends]):
            E=dict(zip(ends,choice))
            h=[0]*(D+1)
            for i in range(3):
                h[i]=E[i]-sum(h[j]*C(n-D,i-j) for j in range(i))
                h[D-i]=E[n-i]-sum(h[D-j]*C(n-D,i-j) for j in range(i))
            o=[sum(x*row[k] for x,row in zip(h,rows)) for k in range(len(rows[0]))]
            x=[0]*m
            for k,g,d,q,u,v,col in steps:
                delta=((base[k] if k<=n else 0)-o[k]-sum(a*b for a,b in zip(col,x)))%g
                if delta%d:break
                t=(delta//d*u)%q
                x=[(xi+t*vi)%420 for xi,vi in zip(x,v)]
            else:
                o=[v+sum(xi*row[k] for xi,row in zip(x,rows[3:D-2])) for k,v in enumerate(o)]
                assert all((o[k]-(base[k] if k<=n else 0))%g==0 for k,g in modcols)
                yield ip,base,tuple(E.items()),o[:n+2]
cases=list(cosets())
print("compatible pin-and-endpoint cosets",len(cases),"kernel index",V.det(),
      "cut counts",list(map(len,cuts)),flush=True)

start=monotonic()
hits=leaves=nodes=finished=0
first=None
bycase=Counter()
def scan(ip,base,E,o):
    global hits,leaves,nodes,first
    lo=[max(l,a) for l,a in zip(low[:29],base)]+low[29:]
    hi=[min(h,a+v) for h,a,v in zip(high[:29],base,caps)]+high[29:]
    for k,v in E:lo[k]=hi[k]=v
    if any(l>h for l,h in zip(lo,hi)):return
    # Recenter, without changing the coset.
    cen=np.linalg.lstsq(norm.T,((np.array(lo)+hi)*0.5-o)/wid,rcond=None)[0]
    cen=list(map(int,np.rint(cen)))
    o=[v+sum(x*row[k] for x,row in zip(cen,Z)) for k,v in enumerate(o)]
    strips=[]
    for group in cuts:
        ss=[]
        for mult,c in group:
            l=sum(x*((lo[k] if x>0 else hi[k])-o[k]) for k,x in mult)
            h=sum(x*((hi[k] if x>0 else lo[k])-o[k]) for k,x in mult)
            g=reduce(gcd,c)
            ss.append((tuple(t//g for t in c),cd(l,g),h//g))
        strips.append(ss)
    # Vectorize enumeration of the last coordinate. All unvectorized
    # arithmetic above is arbitrary-precision integer arithmetic.
    zmat=np.array(Z,np.int64)
    def visit(j,suf):
        global hits,leaves,nodes,first
        nodes+=1
        if nodes%4096==0 and monotonic()-start>235:raise TimeoutError
        l=u=None
        for c,lowb,highb in strips[j]:
            y=sum(a*b for a,b in zip(c[1:],suf))
            ll,uu=cd(lowb-y,c[0]),(highb-y)//c[0]
            l=ll if l is None else max(l,ll);u=uu if u is None else min(u,uu)
            if l>u:return
        if j:
            for x in range(l,u+1):visit(j-1,(x,)+suf)
            return
        v=[a+sum(x*r[k] for x,r in zip(suf,Z[1:])) for k,a in enumerate(o)]
        assert all(abs(a)+max(abs(l),abs(u))*abs(b)<2**62 for a,b in zip(v,Z[0]))
        x=np.arange(l,u+1,dtype=np.int64)
        leaves+=len(x)
        for k in (3,25,4,24,5,23,6,22,18,10,19,9,12,16,14,7,21,8,20,11,17,13,15,0,1,2,26,27,28,29):
            y=v[k]+x*Z[0][k]
            ok=(y>=lo[k])&(y<=hi[k])
            x=x[ok]
            if k<=28:
                yy=(y[ok]-base[k])//gg[k]
                x=x[dom[k][yy].astype(bool)]
            if not len(x):return
        hits+=len(x);bycase[ip]+=len(x)
        if first is None:
            first=(ip,[a+int(x[0])*b for a,b in zip(v,Z[0])])
    visit(m-1,())
try:
    for case in cases:
        scan(*case);finished+=1
except TimeoutError:pass
print("finished",finished,"of",len(cases),"nodes",nodes,"leaves",leaves,
      "exact shell+pin witnesses",hits,"by pattern",sorted(bycase.items()),
      "first",first,"seconds",round(monotonic()-start,1),flush=True)
```
