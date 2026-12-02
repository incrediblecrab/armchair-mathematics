```python
from functools import cache
from itertools import combinations
from math import comb, prod
from time import monotonic
import numpy as np
import sympy as sp

D=[(a,b) for a,b in combinations(range(10),2) if 1<b-a<9]
bit={p:1<<i for i,p in enumerate(D)}
ear=bit[0,2]
U=(1<<len(D))-1

def bits(A):
    while A:
        z=A&-A
        yield z.bit_length()-1
        A-=z

def decode(A):
    return [D[i] for i in bits(A)]

def cross(p,q):
    a,b=p; c,d=q
    return a<c<b<d or c<a<d<b

packets=[sum(bit[p] for p in P) for h in (2,3) for P in combinations(D,h)
         if not any(cross(p,q) for p,q in combinations(P,2))]
inert=[P for P in packets if P&ear]
active=[P for P in packets if not P&ear]
I=(1<<len(inert))-1
ic=[sum(1<<j for j,P in enumerate(inert) if P&(1<<i)) for i in range(len(D))]

@cache
def triang(a,b):
    if b-a<=2:
        return np.zeros(1,dtype=np.uint64)
    return np.concatenate([(triang(a,j)[:,None]|triang(j,b)[None,:]|
                            np.uint64(bit.get((a,j),0)|bit.get((j,b),0))).ravel()
                           for j in range(a+1,b)])

def cat(j):
    return comb(2*j,j)//(j+1)

def columns(T):
    return [int.from_bytes(np.packbits((T&np.uint64(b))!=0,bitorder="little").tobytes(),"little")
            for b in bit.values()]

# All inert packets contain (0,2), so they are mutually compatible and
# change neither x nor y. Find padding to EXACTLY four distinct packets.
def pad(avail,common,r):
    if avail.bit_count()<r:
        return None
    if not common:
        return tuple(inert[j] for j in list(bits(avail))[:r])
    if not r:
        return None
    choices=min((avail&~ic[c] for c in bits(common)), key=int.bit_count)
    for j in bits(choices):
        rest=pad(avail^(1<<j),common&inert[j],r-1)
        if rest is not None:
            return (inert[j],)+rest
    return None

def optimize(k,seconds):
    T=triang(0,9+k)
    S=T[(T&ear)!=0]; X=T[(T&ear)==0]
    assert len(S)==cat(7+k) and len(T)==cat(8+k)
    sc=columns(S); xc=columns(X)
    xf=(1<<len(X))-1; sf=(1<<len(S))-1
    rows=[]
    for P in active:
        u=xf; h=0; ip=0
        for c in bits(P):
            u &= xc[c]
            h |= sc[c]
            ip |= ic[c]
        assert u
        rows.append((u.bit_count(),P,u,sf^h,ip))
    rows.sort(reverse=True)
    wt,ps,ext,loss,ip=map(list,zip(*rows))
    N=len(ps)
    incidence=[sum(1<<j for j,P in enumerate(ps) if P&(1<<i)) for i in range(len(D))]
    adj=[]
    for j,P in enumerate(ps):
        h=0
        for i in bits(P):
            h |= incidence[i]
        adj.append(h&~((1<<(j+1))-1))
    champ=(-len(S)-1,0,0,())
    def evaluate(a,b,path,avail,common):
        nonlocal champ
        if a-b<=champ[0]:
            return
        tail=pad(avail,common,4-len(path))
        if tail is not None:
            G=tuple(ps[i] for i in path)+tail
            assert len(set(G))==4 and all(p&q for p,q in combinations(G,2))
            assert not (G[0]&G[1]&G[2]&G[3])
            champ=(a-b,a,b,G)
    for i in range(N):
        evaluate(wt[i],loss[i].bit_count(),(i,),ip[i],ps[i])

    deadline=monotonic()+seconds
    nodes=0
    class Limit(Exception): pass
    def dfs(cand,u,v,path,avail,common):
        nonlocal nodes
        a=u.bit_count(); b=v.bit_count(); left=4-len(path)
        while cand:
            z=cand&-cand; i=z.bit_length()-1; cand-=z
            if a+left*wt[i]-b<=champ[0]:
                break
            nodes+=1
            if nodes%8192==0 and monotonic()>deadline:
                raise Limit
            u1=u|ext[i]; v1=v|loss[i]
            a1=u1.bit_count(); b1=v1.bit_count()
            common1=common&ps[i]
            if left==1:
                if not common1:
                    evaluate(a1,b1,path+(i,),0,0)
                continue
            avail1=avail&ip[i]
            path1=path+(i,)
            evaluate(a1,b1,path1,avail1,common1)
            more=cand&adj[i]
            if more and a1+(left-1)*wt[(more&-more).bit_length()-1]-b1>champ[0]:
                dfs(more,u1,v1,path1,avail1,common1)
    try:
        dfs((1<<N)-1,0,0,(),I,U)
        exact=True
    except Limit:
        exact=False
    print("inflation k (0 = base r=3 layer), exact maximum established, nodes, gain,x,y,G:",
          k,exact,nodes,*champ[:3],[decode(P) for P in champ[3]],flush=True)
    return champ

layer3=optimize(0,70)
best=optimize(3,120)

# Independent symbolic certificate for the k=3 champion. Given its union
# B of old chords plus the star ear, invert the containment counts on 2^B.
def face_term(R):
    faces=[list(range(10))]
    for a,b in decode(R):
        for i,F in enumerate(faces):
            if a in F and b in F:
                u,v=F.index(a),F.index(b)
                assert 1<v-u<len(F)-1
                faces[i:i+1]=[F[u:v+1],F[:u+1]+F[v:]]
                break
        else:
            return None
    root=next(F for F in faces if 0 in F and 9 in F)
    return len(root)-2,prod(cat(len(F)-2) for F in faces if F is not root)

def symbolic(G):
    union=ear
    for p in G:
        union |= p
    basis=[1<<i for i in bits(union)]
    d=len(basis)
    ms=[0]
    for b in basis:
        ms += [v|b for v in ms]
    cx=[int(not t&ear and any((t&p)==p for p in G)) for t in ms]
    cy=[int(bool(t&ear) and any(not t&p for p in G)) for t in ms]
    for i in range(d):
        for m in range(1<<d):
            if m&(1<<i):
                cx[m]-=cx[m^(1<<i)]
                cy[m]-=cy[m^(1<<i)]
    xx=[0]*9; yy=[0]*9
    for R,a,b in zip(ms,cx,cy):
        if a or b:
            term=face_term(R)
            if term:
                j,c=term
                xx[j]+=c*a; yy[j]+=c*b
    return xx,yy

xx,yy=symbolic(best[3])
assert [sum(v*cat(3+j) for j,v in enumerate(vec)) for vec in (xx,yy)]==list(best[1:3])
k=sp.symbols('k')
ratio=1; delta=0
for j,(a,b) in enumerate(zip(xx,yy)):
    if j:
        ratio*=2*(2*k+2*j-1)/(k+j+1)
    delta+=(a-b)*ratio
p,q=sp.fraction(sp.factor(delta))
z=sp.symbols('z')
print("k=3 champion x,y Catalan coefficients (indices j=0..8 multiply C_(k+j)):",xx,yy)
print("its (x-y)/C_k:",p,"/",q)
print("numerator coefficients descending after k=z+3:",sp.Poly(p.subs(k,z+3),z).all_coeffs())
```
