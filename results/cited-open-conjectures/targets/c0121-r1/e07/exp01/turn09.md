```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, gcd
from time import monotonic
import numpy as np

# Certify full Laurent rows on unbounded power orthants for p(4,10).
# Fix K_1,K_3 <= C. These are counts of left endpoint projections in
# odd wings; neither the even-wing counts nor the three powers are fixed.
T=((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11))
U=tuple(256**i for i in range(9))
bias=128*sum(U)
def at(k,i): return ((k+bias) >> (8*i) & 255)-128
def arc(a,b): return tuple(sorted((a%12,b%12)))
def cross(e,t): return e[0]<t[0]<e[1]<t[1] or t[0]<e[0]<t[1]<e[1]
def conv(A,B):
    F=Counter()
    for x,v in A.items():
        for y,w in B.items(): F[x+y]+=v*w
    return F
@cache
def P(t):
    a,b=t
    if b-a in (1,11): return {0:1}
    if t in T: return {U[T.index(t)]:1}
    e=next(e for e in T if cross(e,t)); c,d=e
    F=conv(P(arc(a,c)),P(arc(b,d)))
    F.update(conv(P(arc(a,d)),P(arc(b,c))))
    return {k-U[T.index(e)]:v for k,v in F.items()}

def group(A,C):
    G=defaultdict(dict)
    for k,v in A.items():
        i,j=-at(k,6),-at(k,8)
        assert min(i,j)>=0
        if max(i,j)<=C: G[i,j][k]=v
    return G
def mult(A,B,C):
    G=defaultdict(dict)
    for (i,j),f in A.items():
        for (k,l),g in B.items():
            if i+k>C or j+l>C: continue
            out=G[i+k,j+l]
            for x,v in f.items():
                for y,w in g.items():
                    z=x+y; out[z]=out.get(z,0)+v*w
    return G

def prepare(C):
    E=group({0:1},C)
    powers=[]; origins=[]
    for t,bound in zip(((4,7),(1,10),(4,10)),(C,C,2*C)):
        A=P(t); G=group(A,C)
        ((o,v),)=G[0,0].items()
        assert v==1
        origins.append(o)
        B=group({k-o:v for k,v in A.items() if k!=o},C)
        assert (0,0) not in B
        L=[E]
        for _ in range(bound): L.append(mult(L[-1],B,C))
        assert not mult(L[-1],B,C)
        powers.append(L)
    basis={}
    for i,j,k in product(*[range(len(p)) for p in powers]):
        if i+j+k>2*C: continue
        F=mult(mult(powers[0][i],powers[1][j],C),powers[2][k],C)
        if F: basis[i,j,k]=F
    return tuple(origins),basis

def tables(mask,C,basis):
    # Coefficient at normalized exponent key is exactly a polynomial in
    # binom(a,i) binom(b,j) binom(c,k), obtained by Ptolemy multiplication.
    G=group({0:1},C); offset=0
    for t in ((1,4),(7,10)): G=mult(G,group(P(t),C),C)
    for i in range(4):
        bit=mask>>i&1
        t=arc(3*i+2,3*i+4) if bit else arc(3*i+1,3*i+3)
        shift=(2*bit-1)*U[5+i]
        G=mult(G,group({k-shift:v for k,v in P(t).items()},C),C)
        offset+=shift
    exps=tuple(basis); F=defaultdict(list)
    for it,I in enumerate(exps):
        for B in mult(G,basis[I],C).values():
            for k,v in B.items(): F[k].append((it,v))
    return offset,exps,F

def hybrid(A,axis,D,s):
    # Tensor Newton certificate: retain the values at 1,...,s-1 and
    # all forward differences of orders 0,...,D at s.
    X=np.moveaxis(A,axis,-1); parts=[X[...,:s-1]]; Y=X[...,s-1:]
    for k in range(D+1):
        parts.append(Y[...,:1])
        if k<D: Y=np.diff(Y,axis=-1)
    return np.moveaxis(np.concatenate(parts,axis=-1),-1,axis)

def weight(p,I):
    return comb(p[0],I[0])*comb(p[1],I[1])*comb(p[2],I[2])

def run(mask,C,origins,basis):
    offset,I,F=tables(mask,C,basis)
    small=tuple(product(range(1,C+1),range(1,C+1),range(1,2*C+1)))
    aliveI=[sum(1<<n for n,p in enumerate(small) if all(v>=e for v,e in zip(p,i))) for i in I]
    ids={}; profiles=[]; support=[]; data={}
    for k,f in F.items():
        g=gcd(*(v for t,v in f)); f=tuple((t,v//g) for t,v in f)
        if f not in ids:
            ids[f]=len(profiles); profiles.append(f)
            a=0
            for t,v in f: a|=aliveI[t]
            support.append(a)
        data[k]=(ids[f],g)

    def witness(key,j,p):
        w=[weight(p,i) for i in I]
        shift=tuple(at(offset,t)+sum(n*at(o,t) for n,o in zip(p,origins)) for t in range(9))
        o=key-at(key,j)*U[j]
        row={}
        for k,f in F.items():
            if k-at(k,j)*U[j]!=o: continue
            v=sum(w[t]*b for t,b in f)
            if v: row[at(k,j)+shift[j]]=v
        return (mask,C,p,j,tuple(None if t==j else at(key,t)+shift[t] for t in range(9)),
                min(row),tuple(row.get(q,0) for q in range(min(row),max(row)+1)))

    constraints={}; triples=0; linecount=0
    for j in range(4):
        u=U[j]; lines=defaultdict(list)
        for k in F: lines[k-at(k,j)*u].append(at(k,j))
        linecount+=len(lines)
        for o,qs in lines.items():
            ever=prev=0; last=None
            for q in sorted(qs):
                key=o+q*u; mid,gm=data[key]
                if q-1!=last: prev=0
                cur=support[mid]; holes=cur&ever&~prev
                if holes:
                    return "HOLE",witness(key,j,small[(holes&-holes).bit_length()-1])
                ever|=cur; prev=cur; last=q
                if key-u not in data or key+u not in data: continue
                triples+=1
                left,gl=data[key-u]; right,gr=data[key+u]
                sig=(mid,min(left,right),max(left,right))
                num=gl*gr; den=gm*gm
                old=constraints.get(sig)
                if old is None or num*old[1]>den*old[0]:
                    g=gcd(num,den)
                    constraints[sig]=(num//g,den//g,key,j)
    # For equal normalized polynomial profiles only the strongest comparison
    # needs checking. In each remaining comparison certify den*M^2-num*L*R.
    pending=list(constraints.items()); degrees=(2*C,2*C,4*C)
    for s in (1,3,6):
        shape=tuple(s+d for d in degrees)
        grid=tuple(product(*(range(1,n+1) for n in shape)))
        W=np.array([[weight(p,i) for p in grid] for i in I],dtype=np.int64)
        cap=2**63-1
        @cache
        def values(i):
            f=profiles[i]; bound=sum(v*int(W[t,-1]) for t,v in f)
            dtype=np.int64 if bound<=cap else object
            A=np.zeros(len(grid),dtype=dtype)
            for t,v in f: A+=v*W[t].astype(dtype,copy=False)
            return A
        unresolved=[]
        for start in range(0,len(pending),96):
            chunk=pending[start:start+96]
            for fast in (True,False):
                batch=[]
                for sig,meta in chunk:
                    m,l,r=sig; num,den,_,_=meta
                    vmax=max(den*int(values(m)[-1])**2,
                             num*int(values(l)[-1])*int(values(r)[-1]))
                    if (vmax<=cap)==fast: batch.append((sig,meta))
                if not batch: continue
                dtype=np.int64 if fast else object
                m,l,r=(np.stack([values(sig[i]) for sig,_ in batch]).astype(dtype,copy=False)
                       for i in range(3))
                num,den=(np.array([meta[i] for _,meta in batch],dtype=dtype)[:,None] for i in (0,1))
                gap=(den*(m*m)-num*(l*r)).reshape((len(batch),)+shape)
                bad=np.argwhere(gap<0)
                if len(bad):
                    n,*idx=map(int,bad[0]); _,_,key,j=batch[n][1]
                    return "LC FAILURE",witness(key,j,tuple(t+1 for t in idx))
                # Both products have nonnegative forward differences at all
                # positive grid points (binomial-basis product formula).
                # Each intermediate difference of either product is bounded
                # by that product at the far corner. Thus int64 is exact
                # whenever the per-comparison corner bound passed above.
                for axis,d in enumerate(degrees,1): gap=hybrid(gap,axis,d,s)
                flags=(gap<0).reshape(len(batch),-1).any(axis=1)
                unresolved.extend(b for b,flag in zip(batch,flags) if flag)
        values.cache_clear()
        if not unresolved:
            return "certified",len(F),linecount,triples,len(constraints),s
        pending=unresolved
    return "inconclusive",len(F),linecount,triples,len(constraints),len(pending)

start=monotonic(); stats=defaultdict(Counter)
for C in (1,2):
    origins,basis=prepare(C)
    for mask in (15,13,5,10,7,14,11,3,6,9,12,1,2,4,8,0):
        if monotonic()-start>225: break
        result=run(mask,C,origins,basis)
        print("odd-wing cap",C,"mask",mask,result,flush=True)
        stats[C][result[0]]+=1
        if result[0]=="certified":
            for name,v in zip(("coefficients","lines","triples","distinct constraints"),result[1:5]):
                stats[C][name]+=v
        if result[0] in ("HOLE","LC FAILURE"): break
    if monotonic()-start>225 or result[0] in ("HOLE","LC FAILURE"): break
print("unbounded positive power orthants", {C:dict(v) for C,v in stats.items()})
```
