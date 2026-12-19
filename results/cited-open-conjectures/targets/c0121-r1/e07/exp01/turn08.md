```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np

# Test unbounded, independently varying powers on the three routes, not
# just a large finite grid. Use the p(4,10) central diagonal. In the two
# odd wings cap the numbers of left projections by C; the two even wing
# exponents and all four potentially nontrivial slice directions are free.
T=((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11))
U=tuple(256**i for i in range(9))
bias=128*sum(U)
def at(k,i): return ((k+bias)>>(8*i)&255)-128
def arc(a,b): return tuple(sorted((a%12,b%12)))
def cross(e,t): return e[0]<t[0]<e[1]<t[1] or t[0]<e[0]<t[1]<e[1]
def conv(A,B):
    C={}
    for k,v in A.items():
        for l,w in B.items():
            z=k+l; C[z]=C.get(z,0)+v*w
    return C
@cache
def P(t):
    a,b=t
    if b-a in (1,11): return {0:1}
    if t in T: return {U[T.index(t)]:1}
    e=next(e for e in T if cross(e,t)); c,d=e
    A=Counter(conv(P(arc(a,c)),P(arc(b,d))))
    A.update(conv(P(arc(a,d)),P(arc(b,c))))
    return {k-U[T.index(e)]:v for k,v in A.items()}

def group(A,C):
    G=defaultdict(dict)
    for k,v in A.items():
        i,j=-at(k,6),-at(k,8)
        assert i>=0 and j>=0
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
        # Unique zero-cost term; dividing by it is a Laurent translation.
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
    return origins,basis

def tables(mask,C,basis):
    G=group({0:1},C); offset=0
    for t in ((1,4),(7,10)):
        G=mult(G,group(P(t),C),C)
    for i in range(4):
        bit=mask>>i&1
        t=arc(3*i+2,3*i+4) if bit else arc(3*i+1,3*i+3)
        shift=(2*bit-1)*U[5+i]
        G=mult(G,group({k-shift:v for k,v in P(t).items()},C),C)
        offset+=shift
    exps=list(basis)
    polys={}
    for it,I in enumerate(exps):
        F=mult(G,basis[I],C)
        for B in F.values():
            for k,v in B.items():
                if k not in polys: polys[k]=[0]*len(exps)
                polys[k][it]=v
    return offset,exps,polys

# A coefficient is exactly sum_I f_I binom(a,I0)binom(b,I1)binom(c,I2).
# Its support therefore stabilizes independently at (C,C,2C).
# The midpoint gaps have multidegree at most (2C,2C,4C).
def evaluations(I,grid):
    return np.array([[comb(a,i)*comb(b,j)*comb(c,k) for a,b,c in product(*grid)]
                     for i,j,k in I],dtype=object)
def hybrid(A,axis,D,s):
    # f(1),...,f(s-1), followed by all forward differences at s:
    # entrywise nonnegativity certifies f(x)>=0 for every integer x>=1.
    X=np.moveaxis(A,axis,-1)
    parts=[X[...,:s-1]]
    Y=X[...,s-1:]
    for k in range(D+1):
        parts.append(Y[...,:1])
        if k<D: Y=np.diff(Y,axis=-1)
    return np.moveaxis(np.concatenate(parts,axis=-1),-1,axis)
def run(mask,C,origins,basis):
    offset,I,F=tables(mask,C,basis)
    keys=list(F); ix={x:i for i,x in enumerate(keys)}
    B=np.array([F[x] for x in keys],dtype=object)
    degrees=(2*C,2*C,4*C)
    sg=[range(1,d//2+1) for d in degrees]
    support=(B@evaluations(I,sg))!=0
    power_support=list(product(*sg))
    def witness(key,j,p):
        w=[comb(p[0],a)*comb(p[1],b)*comb(p[2],c) for a,b,c in I]
        shift=offset+sum(x*y for x,y in zip(p,origins))
        u=U[j]; o=key-at(key,j)*u
        row={}
        for q in range(-48,49):
            if (v:=sum(a*b for a,b in zip(w,F.get(o+q*u,()))))): row[q+at(shift,j)]=v
        return (mask,C,p,j,tuple(None if t==j else at(key+shift,t) for t in range(9)),
                min(row),tuple(row.get(q,0) for q in range(min(row),max(row)+1)))
    triples=[]
    for j in range(4):
        u=U[j]; lines=defaultdict(list)
        for k in keys: lines[k-at(k,j)*u].append(at(k,j))
        for o,qs in lines.items():
            qs.sort()
            for s,p in enumerate(power_support):
                vals=[q for q in qs if support[ix[o+q*u],s]]
                if vals and vals[-1]-vals[0]+1!=len(vals):
                    return "HOLE",witness(o,j,p)
            for q in qs:
                k=o+q*u
                if k-u in ix and k+u in ix:
                    triples.append((ix[k-u],ix[k],ix[k+u],j))
    if not triples: return "certified",len(F),0,1
    pending=np.array(triples,dtype=np.intp)
    for s in (1,3,6):
        grid=[range(1,s+d+1) for d in degrees]
        W=evaluations(I,grid)
        shape=tuple(map(len,grid)); unresolved=[]
        for start in range(0,len(pending),160):
            v=pending[start:start+160]
            l,m,r=(B[v[:,i]]@W for i in range(3))
            gap=(m*m-l*r).reshape((len(v),)+shape)
            bad=np.argwhere(gap<0)
            if len(bad):
                n,*idx=map(int,bad[0])
                return "LC FAILURE",witness(keys[v[n,1]],int(v[n,3]),tuple(t+1 for t in idx))
            for axis,d in enumerate(degrees,1): gap=hybrid(gap,axis,d,s)
            bad=(gap<0).reshape(len(v),-1).any(axis=1)
            if bad.any(): unresolved.append(v[bad])
        if not unresolved: return "certified",len(F),len(triples),s
        pending=np.concatenate(unresolved)
    return "inconclusive",len(F),len(triples),len(pending)

start=monotonic(); stats=defaultdict(Counter)
for C in (1,2):
    origins,basis=prepare(C)
    for mask in (15,13,5,10,7,14,11,3,6,9,12,1,2,4,8,0):
        if monotonic()-start>215: break
        result=run(mask,C,origins,basis)
        print("odd-wing cap",C,"mask",mask,result,flush=True)
        stats[C][result[0]]+=1
        if result[0] in ("HOLE","LC FAILURE"): break
    if monotonic()-start>215 or result[0] in ("HOLE","LC FAILURE"): break
print("unbounded positive power orthants by cap",dict(stats))
```
