```python
# Solver-free replay. Generate six-families by splitting 5+1, rather than
# by the six-point canonical augmentation that produced the certificate.
import base64, zlib, hashlib, itertools as it
from math import comb
from fractions import Fraction
import numpy as np

enc = 'c-nJF6lMSchf#Wz9;HVdouDQ#N{`Z`^a!O7EZ`ne^oLkZ6q?%dl)8)SI|m9)tURr04oOa|G^ys?wZX5SQh7o&Ll_qd4HFLw<-kf4D^Dryz|D!3CRTo+=ztq6gMu!Y%LqvqH4G^911n|*e1KAUnEfzy=rqh-xB#W{gC+b2nudjUg(MRS4GX^vMeH=S!k<w5)7t)lqABek5Gq&D^B=wKgMkBkScobQM!_f;1;Y;<kpJ@^1V%$*6riLFFUHY8pdnZg^`9pB?$m42%r!RpKbrps5lC1{8*|M>NK=3I>}XsJCLnNWVDf3M#%Mh;n8Ah4fw6a28~*e-+O8Z0qhJ(_f{|H25DV0tQ2A|pevj50!?-<3EcpBq)qR(<N86c$ssBmo_=Qz6cJYEI_{}vIWWwu?&(V;1jE1R9c<nzHikhAt@c%<G$18d?y^#~&l#X8<n}gk+3DN|{E8hJ@(TDC1-X)O!NJG|Ny#BCSg_;f&KA@(9ZA<=*)=#5g6pVsVFbZe}0Hoz`H2'
raw = zlib.decompress(base64.b85decode(enc))
Y = np.frombuffer(raw, dtype='<i8')
den = 5040
C = Y[:512].reshape(4,8,4,4)
W, Z = {}, {0:0}
p = 512
for i,s,t in it.product(range(2), range(5), range(4)):
    if s+t <= 4:
        W[i,s,t] = int(Y[p]); p += 1
for s in range(1,5):
    Z[s] = int(Y[p]); p += 1
phi = Y[p:].reshape(8,2,67)
assert (np.diff(C,axis=2)<=0).all() and (np.diff(C,axis=3)<=0).all()
assert min(W.values())>=0 and min(Z.values())>=0
for s in range(1,5):
    assert all(Z[s]<=W[i,s,4-s] for i in range(2))
for i in range(2):
    for j,d in enumerate((252,224,189,144,84)):
        assert sum(comb(6,s)*comb(3,t)*v for (ii,s,t),v in W.items()
                   if ii==i and s+t==j)==den*comb(9,j)*d
assert sum(comb(6,s)*comb(3,4-s)*Z[s] for s in range(1,5))==den*comb(9,4)*42
assert Z[4]==0
print("certificate SHA256", hashlib.sha256(raw).hexdigest(), flush=True)

def bits(g):
    while g:
        b=g&-g
        yield b.bit_length()-1
        g-=b

def families(g,avail):
    yield g
    while avail:
        bit=avail&-avail; avail-=bit
        a=bit.bit_length()-1
        yield from families(g|bit,avail&~sup[a])
sup=[sum(1<<b for b in range(32) if a&b==a) for a in range(32)]
five=sorted(families(0,(1<<32)-1))
def face_class(g):
    H=list(bits(g))
    rk=[a.bit_count() for a in H]
    vc=max((s.bit_count() for s in range(32)
            if len({a&s for a in H})==1<<s.bit_count()),default=-1)
    return (len(H),min(rk,default=-1),max(rk,default=-1),vc)
classes=[face_class(g) for g in five]
key=sorted(set(classes)); cid=np.array([key.index(c) for c in classes])
assert len(five)==7581 and len(key)==67
F5=np.array(five,dtype=np.uint64)
s5=np.array([g.bit_count() for g in five])
per=list(it.permutations(range(5)))
im=np.array([[1<<sum(1<<p[j] for j in bits(a)) for p in per] for a in range(32)],
            dtype=np.uint32)
unseen=set(five); low=[]
while unseen:
    g=min(unseen)
    orb=set(map(int,np.bitwise_or.reduce(im[list(bits(g))],axis=0))) if g else {0}
    assert orb<=unseen
    unseen-=orb; low.append((g,len(orb)))
assert len(low)==210

def mask(itb):
    return np.uint64(sum(1<<a for a in itb))
cells=[[mask(a for a in range(64) if a&s==t) for t in range(64) if t&s==t]
       for s in range(64)]
Lmask=[mask(a for a in range(64) if not a&(1<<j)) for j in range(6)]
def cap(g):
    a=g&(g-np.uint64(1)); b=a&(a-np.uint64(1))
    return (g!=0).astype(np.intp)+(a!=0)+(b!=0)
def restrict(G,j,z):
    # Gather consecutive runs of 2^j membership bits; delete coordinate j.
    d=1<<j; seg=np.uint64((1<<d)-1)
    out=np.zeros_like(G)
    for k in range(32//d):
        out |= ((G>>np.uint64((2*k+z)*d))&seg)<<np.uint64(k*d)
    return out

Rlocal=np.full(8,-10**15,dtype=np.int64)
compatible=set()
weighted=checked=0
for g,mult in low:
    ban=0
    for a in bits(g): ban|=sup[a]
    jj=np.flatnonzero((F5&np.uint64(ban))==0)
    G=np.uint64(g)|(F5[jj]<<np.uint64(32))
    checked+=len(G); weighted+=len(G)*mult
    compatible.update((int(cid[np.searchsorted(F5,np.uint64(g))]),int(q))
                      for q in np.unique(cid[jj]))
    dn=G.copy(); up=G.copy()
    for j,lo in enumerate(Lmask):
        dn|=(dn>>np.uint64(1<<j))&lo
        up|=(up<<np.uint64(1<<j))&~lo
    value=np.zeros((8,len(G)),dtype=np.int64)
    for s,cc in enumerate(cells):
        r=s.bit_count()
        if r>4: continue
        ix=np.flatnonzero(np.logical_and.reduce([(G&c)!=0 for c in cc]))
        if r==4:
            assert not len(ix)
            continue
        if not len(ix): continue
        a,b=cap(~dn[ix]&cc[0]),cap(~up[ix]&cc[-1])
        for v in range(8):
            value[v,ix]+=C[r,v,a,b]
    for j,z in it.product(range(6),range(2)):
        face=restrict(G,j,z)
        ii=np.searchsorted(F5,face)
        assert np.array_equal(F5[ii],face)
        value+=phi[:,z,cid[ii]]
    Rlocal=np.maximum(Rlocal,(den*252*(g.bit_count()+s5[jj])-value).max(axis=1))
assert weighted==7828354
print("six-point cases checked / labeled cases represented",checked,weighted,
      "local residual numerators",Rlocal.tolist(),flush=True)

# Enumerate all 65,536 labeled outside patterns. Compute hole bounds by
# inspecting each strict chain, not by using the producer's recurrence.
def chains(v,below):
    for w in range(16):
        if w==v or (v&w)!=(w if below else v): continue
        yield (w,)
        for tail in chains(w,below): yield (w,)+tail
chainlist={(v,b):[(sum(1<<w for w in c),len(c),c[-1]) for c in chains(v,b)]
           for v,b in it.product(range(16),[True,False])}
sh=np.array([[len({a&t for a in bits(g)})==1<<t.bit_count() for t in range(8)]
             for g in range(256)])
Pall=np.arange(65536)
Rout=[]; counts=[]
for s in range(4):
    ts=[t for t in range(8) if t.bit_count()==4-s]
    mx=-10**15; n=0
    for q in range(1<<len(ts)):
        chosen=[ts[j] for j in bits(q)]
        P=Pall
        for t in chosen:
            P=P[sh[P&255,t]&sh[P>>8,t]]
        present=((P[:,None]>>np.arange(16))&1).astype(np.int8)
        valid=np.ones(len(P),dtype=bool)
        score=np.full(len(P),len(chosen)*Z[s],dtype=np.int64)
        holes={}
        for below in (True,False):
            extra=[int(v<8 and any(((v|t)==7 if below else (v&t)==v) for t in chosen))
                   for v in range(16)]
            for v in range(16):
                H=np.full(len(P),extra[v],dtype=np.int8)
                for m,d,farthest in chainlist[v,below]:
                    hit=(P&m)==m
                    H[hit]=np.maximum(H[hit],d+extra[farthest])
                valid&=H+present[:,v]<=1<<(6-s)
                holes[v,below]=np.minimum(H,3)
        for v in range(16):
            fiber=4*(v>>3)+(v&7).bit_count()
            score+=present[:,v]*C[s,fiber,holes[v,True],holes[v,False]]
        for i in range(2):
            h=(P>>(8*i))&255
            for t in range(8):
                if s+t.bit_count()<=4: score-=W[i,s,t.bit_count()]*sh[h,t]
        n+=int(valid.sum())
        if valid.any(): mx=max(mx,int(score[valid].max()))
    Rout.append(mx);counts.append(n)
print("outside cases / residual numerators by inside rank",counts,Rout,flush=True)

Rface=[]
for h in range(5):
    Rface.append(max(sum(comb(3,h-z)*int(phi[4*i+h-z,z,pair[i]])
                         for z in range(2) if 0<=h-z<=3 for i in range(2))
                     for pair in compatible))
print("compatible five-class pairs",len(compatible),"face residual numerators",Rface)
local=sum(comb(3,k)*max(0,int(Rlocal[4*i+k])) for i,k in it.product(range(2),range(4)))
outer=sum(comb(6,s)*max(0,r) for s,r in enumerate(Rout))
faces=6*sum(max(0,r) for r in Rface)
err=Fraction(local+outer+faces,den)
print("upper bound on 42m-D(L)-D(U):",err,"integer floor:",err.numerator//err.denominator)
assert err<1
```
