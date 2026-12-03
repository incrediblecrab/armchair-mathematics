```python
from math import comb
from functools import cache
from collections import defaultdict
import base64, zlib, tempfile, time
from pathlib import Path
import numpy as np
from scipy import __version__ as scipy_version
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

# Retain a printable generator for the actual incompatible-class bins.
# It takes no input files and does not rely on an LP objective or status.
source = r'''
from math import comb
from functools import cache
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

@cache
def graph(d,zero):
    s=d//2
    J=np.arange(d+1,dtype=np.int16)
    P=np.array([[(v&((1<<j)-1)).bit_count() for j in range(d+1)]
                for v in range(1<<d)],dtype=np.int16)
    k=P[:,-1]; peak=(2*P-J).max(axis=1)
    vs=[(a,int(v),b) for a in range(s+1-zero) for b in range(s+1-zero-a)
        for v in np.flatnonzero(peak>=np.maximum(2*a,2*k+2*b-d))]
    A,S,D=np.array(vs,dtype=np.int32).T
    K=k[S]; F=P[S].T-A; Y=F-(K+D-A)
    products=np.array([(A+2*r-P[S,2*r]<=r)&(D+K-P[S,2*r+1]<=s-r)
                       for r in range(s+1)])
    assert products.any(axis=0).all()
    return J,P,A,S,D,K,F,Y,products

def insert(bins,batch,W,F,Y,d):
    if not len(batch): return bins
    if not bins: return [(int(W[v]),(int(v),)) for v in batch]
    full=(1<<len(batch))-1
    H=[{c:bits(x>=c) for c in range(-32,33)} for x in F[:,batch]]
    Q=[{c:bits(x>=c) for c in range(-32,33)} for x in Y[:,batch]]
    @cache
    def conflict(v):
        good=0
        for j in range(d+1):
            good |= H[j][j-int(F[j,v])]&Q[j][j-d-int(Y[j,v])]
        return full^good
    groups=defaultdict(list); out=[]
    for mult,cl in bins:
        m=full
        for v in cl:
            m &= conflict(v)
            if not m: break
        if m: groups[m].append([mult,cl])
        else: out.append((mult,cl))
    conflict.cache_clear()
    if not groups:
        return bins+[(int(W[v]),(int(v),)) for v in batch]
    keys=sorted(groups); left=[groups[m] for m in keys]
    supply=np.array([sum(c for c,_ in g) for g in left],dtype=np.int64)
    nl=len(keys); nb=(len(batch)+7)//8
    packed=np.frombuffer(b"".join(m.to_bytes(nb,"little") for m in keys),
                         dtype=np.uint8).reshape(nl,nb)
    columns=defaultdict(list)
    for begin in range(0,nb,64):
        block=np.unpackbits(packed[:,begin:begin+64],axis=1,bitorder="little")
        sig=np.packbits(block.T,axis=1,bitorder="little")
        for j,row in enumerate(sig):
            k=8*begin+j
            if k==len(batch): break
            columns[row.tobytes()].append(int(batch[k]))
    sigs=sorted(columns); right=[columns[s] for s in sigs]
    nr=len(right); src=nr+nl; sink=src+1
    demand=np.array([sum(int(W[v]) for v in g) for g in right],dtype=np.int64)
    xx=[np.full(nl,src,dtype=np.int32),nl+np.arange(nr,dtype=np.int32)]
    yy=[np.arange(nl,dtype=np.int32),np.full(nr,sink,dtype=np.int32)]
    cc=[supply,demand]
    for j,key in enumerate(sigs):
        ii=np.flatnonzero(np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                                       bitorder="little")[:nl])
        if ii.size:
            xx.append(ii); yy.append(np.full(len(ii),nl+j,dtype=np.int32))
            cc.append(np.minimum(supply[ii],demand[j]))
    assert max(int(demand.max()),int(supply.max()))<2**31
    net=coo_matrix((np.concatenate(cc).astype(np.int32),
                    (np.concatenate(xx),np.concatenate(yy))),
                   shape=(sink+1,sink+1)).tocsr()
    f=maximum_flow(net,src,sink,method="dinic").flow[:nl,nl:nl+nr].tocsr()
    avail=[[[int(W[v]),v] for v in g] for g in right]
    for i,ls in enumerate(left):
        for ptr in range(f.indptr[i],f.indptr[i+1]):
            amt=int(f.data[ptr]); assert amt>=0
            rs=avail[int(f.indices[ptr])]
            while amt:
                lc,cl=ls[-1]; rc,v=rs[-1]
                send=min(lc,rc,amt); assert send>0
                out.append((send,cl+(v,)))
                if send==lc: ls.pop()
                else: ls[-1][0]-=send
                if send==rc: rs.pop()
                else: rs[-1][0]-=send
                amt-=send
        out.extend((c,cl) for c,cl in ls)
    for g in avail: out.extend((c,(v,)) for c,v in g)
    return out

def color(d,zero,p,q):
    J,P,A,S,D,K,F,Y,prod=graph(d,zero)
    W=np.array([C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)],dtype=np.int64)
    sizes=[int(W[m].sum()) for m in prod]
    s=d//2
    assert sizes==[2*(L(p+2*r,r)*L(q+2*s-2*r,s-r)
                      -zero*C(p,r)*C(q,s-r)) for r in range(s+1)]
    bins=[]; rem=W>0
    for r in sorted(range(s+1),key=lambda j:(-sizes[j],j)):
        batch=np.flatnonzero(rem&prod[r]); rem &= ~prod[r]
        bins=insert(bins,batch,W,F,Y,d)
    assert not rem.any()
    return bins,max(sizes)

def verify(d,zero,p,q,bins):
    J,P,A,S,D,K,*_=graph(d,zero)
    W=[C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)]
    cov=[0]*len(W); cost=0; xs=[]; ys=[]; tests=0
    def flush():
        if not xs: return
        x=np.array(xs); y=np.array(ys)
        e=(P[S[x]]+P[S[y]]-J).max(axis=1)
        assert np.all(e<np.maximum(A[x]+A[y],K[x]+K[y]+D[x]+D[y]-d))
        xs.clear(); ys.clear()
    for c,cl in bins:
        assert c>0 and 1<=len(cl)<=d//2+1 and len(cl)==len(set(cl))
        cost+=c
        for i,v in enumerate(cl):
            assert 0<=v<len(W)
            cov[v]+=c
            xs.extend([v]*i); ys.extend(cl[:i])
        tests+=len(cl)*(len(cl)-1)//2
        if len(xs)>20000: flush()
    flush()
    assert cov==W
    return cost,tests
'''
exec(source)
start=time.monotonic()
print("replay environment: numpy",np.__version__,"scipy",scipy_version,flush=True)
print("standalone bin generator + independent verifier, UTF-8/zlib/base85:",
      base64.b85encode(zlib.compress(source.encode(),9)).decode(),flush=True)

new=[(21,27),(3,9),(3,10),(3,11),(3,12),(3,13),(3,14),
     (4,7),(5,5),(6,6),(6,7)]
old=[(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),
     (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,16),(4,4),(4,5),
     (4,6),(4,9),(4,10),(4,21),(5,6),(5,7),(5,10),(5,11),(5,12),
     (6,8),(7,9),(7,17),(7,39),(9,12),(12,16),(13,32),(15,20)]
aux=[(13-2*a-2*b,False,2*a,2*b) for a,b in
     [(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)]]
jobs=aux+[(13,True,p,q) for p,q in new+old]
archive=bytearray(); outcomes={}; passed={}; tests=0; bin_count=0
def put(x):
    x=int(x)
    while x>=128: archive.append((x&127)|128); x>>=7
    archive.append(x)
for d,zero,p,q in jobs:
    if time.monotonic()-start>250: break
    cl,lower=color(d,zero,p,q)
    upper,n=verify(d,zero,p,q,cl)
    assert upper>=lower
    outcomes[d,zero,p,q]=(lower,upper)
    if upper==lower: passed[d,zero,p,q]=upper
    tests+=n; bin_count+=len(cl)
    for z in (d,int(zero),p,q,upper,len(cl)): put(z)
    for mult,vertices in cl:
        put(mult); put(len(vertices)); last=0
        for v in sorted(vertices): put(v-last); last=v
    if (p,q) in new or not zero or upper!=lower or len(outcomes)%10==0:
        print("d,zero,p,q,lower,verified upper,bins:",
              d,int(zero),p,q,lower,upper,len(cl),flush=True)

print("attempted/total:",len(outcomes),len(jobs),"equal lower and upper:",len(passed),
      "actual bins/incompatibilities verified:",bin_count,tests)
print("not exact:",[(k,v) for k,v in outcomes.items() if v[0]!=v[1]])
print("unattempted:",[j for j in jobs if j not in outcomes])
blob=zlib.compress(archive,6)
with tempfile.NamedTemporaryFile(prefix="slack13-replay-bins-",suffix=".zlib",delete=False) as out:
    out.write(blob); path=out.name
assert zlib.decompress(Path(path).read_bytes())==archive
print("literal bin archive:",path,len(blob),"bytes; reproducible with printed generator")

# Test the new rows independently of the earlier parametrized duals.
# For target weight W and seed V of cost c, the exact upper numerator
# at lambda=W[j]/V[j] is W[j]*c + sum H[i]*(V[j]*W[i]-W[j]*V[i])_+.
# Only substitute an upper that verify() actually returned in this run.
layers=[(a,b) for a in range(6) for b in range(6-a)]
H=(8192,3172,1588,598,158,26,3172,968,370,112,22,
   1588,370,98,18,598,112,18,158,22,26)
def weight(p,q):
    return tuple(C(p,a)*C(q,b) for a,b in layers)
def benchmark(p,q):
    return max(2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7))
def one(W,V,c):
    return min((W[j]*c+sum(h*max(0,V[j]*w-W[j]*v)
                             for h,w,v in zip(H,W,V)))//V[j]
               for j in range(len(V)) if V[j])

templ=b'c-kG2>2}jV427?xS?w7wt<yCjF>w<oftDRwO5y#V3QhjpqoegZSAW3_7O(+ZumgK=07q~I5r~0Uh=X`YfOIeh#=@#Pm<UtBEMOg+COvEgTf-)}fZ*UGqKEI%tL_mKQbg*|CFBh@8SQ|f<uioJnT7a_qN0%^6w!iWFcCzBiZB%^kyf>{By@;`$~IU{o;Q;H$Ma#xG9OMuXU%*#p1NoUzS;&$JJ1BmpcQyKo8DZF@8?R=1ua1>%3k%MU5=a$^)S2r@zgi1nCW4+F9EGV9<%_dJInRNbwjrxfCinr+D1#V94Frzg*WTX^bonL=^8RlJKrd;`r0mil_`NPVaDBjY^o#_K@I3$-_cSaHT!P0o*FHf&@Pt7S4=hB_08(tdPA;mxF`Ki9&T6S5|IJvNAB)*NUG!-g&El!qcA(+)W|p=EAGv3x0)(SQYhGq8nB(KI*Tnvz2$C*#k12}XNO#uYn!K^zg}Mdbg8esYXU`%zFmCy`1s}9Gl`EW8xEnrxW0M%@$$;#VyJx|eN&oB4@)xE1z+dO;r8*<=da(Ne@k+?;Sjyr{U1XyAOr'
def ints(buf):
    v=h=0
    for b in buf:
        v|=(b&127)<<h
        if b&128: h+=7
        else: yield v; v=h=0
    assert h==0
it=ints(zlib.decompress(base64.b85decode(templ)))
tags=[]
for _ in range(next(it)):
    kind=next(it)
    tags.append((kind,*(next(it) for j in range(4 if kind==2 else 2))))
forms=[]
for _ in range(next(it)):
    n=next(it)
    forms.append((tuple(next(it) for j in range(n)),tuple(next(it) for j in range(n))))
assert next(it)==0 and next(it,None) is None
from sympy import Matrix
from math import lcm
res=[]
def rect(x,X,y,Y):
    X,y=min(X,Y),max(x,y)
    if x>X or y>Y: return
    if sum(h*w for h,w in zip(H,weight(X,Y)))<=benchmark(x,y): return
    if x==X and y==Y: res.append((x,y)); return
    if X-x>=Y-y:
        m=(x+X)//2; rect(x,m,y,Y); rect(m+1,X,y,Y)
    else:
        m=(y+Y)//2; rect(x,X,y,m); rect(x,X,m+1,Y)
rect(2,486,2,486)
assert len(res)==3090
W=np.array([weight(*z) for z in res],dtype=object)
B=np.array([benchmark(*z) for z in res],dtype=object)
idx=np.arange(len(res))
for R,I in forms[:57]:
    assert all(tags[t][0]==0 for t in R)
    V=np.array([weight(*tags[t][1:]) for t in R],dtype=object)
    c=[]
    for t in R:
        p,q=sorted(tags[t][1:])
        if (13,True,p,q) in outcomes:
            c.append(outcomes[13,True,p,q][1])
        else:
            # This exact seed equality was already independently checked
            # in turn 10 or 12; count such dependencies explicitly below.
            assert (p,q) in old
            c.append(max(2*(L(p+2*r,r)*L(q+12-2*r,6-r)-C(p,r)*C(q,6-r))
                         for r in range(7)))
    inv=Matrix(V[:,I].tolist()).inv()
    den=lcm(*(int(x.q) for x in inv))
    num=np.array([[int(den*inv[i,j]) for j in range(len(I))]
                  for i in range(len(I))],dtype=object)
    y=np.maximum(0,W[idx][:,I]@num)
    bound=(y@np.array(c,dtype=object)+np.maximum(0,den*W[idx]-y@V)@np.array(H))//den
    idx=idx[bound>B[idx]]
print("global exact templates leave:",len(idx),
      "; older seed certificates not regenerated this run:",
      [z for z in old if (13,True,*z) not in outcomes])
remaining=[res[i] for i in idx]
for p,q in new:
    key=(13,True,p,q)
    if key not in outcomes: continue
    c=outcomes[key][1]; V=weight(p,q); before=len(remaining)
    remaining=[z for z in remaining if one(weight(*z),V,c)>benchmark(*z)]
    print("verified scalar dual seed p,q,upper,new pairs closed:",p,q,c,before-len(remaining))
print("finite zero-sextic pairs still unresolved:",remaining)
```
