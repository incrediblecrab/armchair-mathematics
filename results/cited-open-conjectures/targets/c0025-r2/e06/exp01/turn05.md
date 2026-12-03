```python
import base64, zlib, time
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
import numpy as np

start = time.monotonic()
def log(*args):
    print(round(time.monotonic()-start, 2), *args, flush=True)
def unpack(s,dtype):
    return np.frombuffer(zlib.decompress(base64.b64decode(s)),dtype=dtype)
ms = unpack("eNqNlTFOAzEQRe2Ns5iAiCOhiIJiRUWFOACFCw6QkiLFHmFLyk3HMXKUHIWjIK+/h+x3LCfNn3hn3vyZdZSFip8GaqA/UHeI2q82k3rrJh3xXGnoCvr4EtUmQBe1Q4UPvewZYANFnfqEhkYB7vAdnAAgB4YArxhh10YHDEAwehQe7OUdgKN2NQdphJYAsgMCnLIRkNXAxz8grfcN+kHo95K3JYKbgrcv6ADtGXCHYE035J4cDLcRfjQR7tcxNziYmiUnD4XtDJjxV5MDTVdsC32GPtF6eySedAGQRthDvxlw8QW3AGi6ITqM0FALw69WAjfLtPz7kYNu7lUCAU0njqzKAZ2keyHGUiAP8pN5jWUj+Yk9bysTeXJk2CqtZmS85qCjQs8Ji+yOcqmjJoZG8arwQJNnXwEXOzDo2sRSw+sTa7PXQNmSakuVGZeFfxmr/gBAACRY","<u8").reshape(4,52).tolist()
mask = np.unpackbits(unpack("eNoB3AAj/8ysguYDDrNJ3AYhEVBICSJye7SBgBIUgdogy+JufZYRhLMdCbqLkTgLw1paNVAULOAUIyaudO9Buwh65WXQiFVSf8ooS5OixmkBYUi09uDReqsHFfNRDqpkAeclyRuQJV6Q/QAhvM+RBDkz/RrbZnSC+ES8JSZzb28jSymY+IPG9ufTIDGL5iuhYjZZaGTrdFoj/pYkZJ8o4aagnU6hBHJFMGH7VhgRE2ZgFnVKIz2medJg1wKIOATbxIIBWAjtS035YDUatq5Ukjj8gAkn5ACGOMJINgvKsS4078CdpmDp","u1"))[:1755]
trep = unpack("eNoFwWtMzVEAAPDz+J//eZ+zthqt9SGbpRbTNBtSGVMtq7QytlJzK6HWVjKb3alm6PGhq4ymWTbTrOWxIvJYjWseJRXSCC2PhKXF7hea3y9A08GU24Db1Spng+0yCWaWhthImUFH+E0nX+8D92E1LNd/nAgZCqp1LHsPm3COCNeLulP9JfEixdylXe5hVYmH3AASJAxfgNvcUgvkmBNLV4o8+Bjn8GnqF0PAjzIwlaFqEsWTs9riMjkMO6TAAbKJn2fNMpdWyWRhUTH1umNIaS+RoMTUWr85wB7avc5xPSg/0m+qHvbYSNJLGphfGn4bFzp5rAp5WJBN0kGoTk7ANziTz8obpJefcaPtEdpGp+Ao+YCSTTgbgCNkCCXaFSQaHxJF7JeE7BjtRN3oO4jkS8EcLZCPdDH6hxdJJdjvrrHXSRBrhhEoSsToHfaBWgeviGKQqbdij7gsKsWEXK/LtGP67S4QTLaQk/qt/Mk8nKC1qgX2Ga8cN22o2HTwCucpbKQXaT9r4ZD+oGGG0t94idot37nPcAw557zE2daLs9EysZ0vuOUsDhSIQboH3MOveJ1uBS9cpoAhtkS26M9iWH/FWWC5+xz6nNWiSSdB6/rIgKo0G8k8myBTMg2cwNx12DVbo4PlJTVm400sbEXd4AmosNEqyk7LdnYUdsBC4jOJYBQ14lJZYzPcgJzDdxQA8yDNzAg/aLSTzoyJE+P2FKtVPpyibuESGGJ28i/uAuqDPcTjFLn1KA7lkYM0laeAUnIa5+Msmm4TbKq4Sj+JWr2Zv1a5/D/dxKaE","<u2")
def act(m,v):
    ans=0
    while v:
        t=v&-v; ans ^= m[t.bit_length()-1]; v ^= t
    return ans
pts=[1<<47]; ix={pts[0]:0}
for v in pts:
    for m in ms:
        w=act(m,v)
        if w not in ix: ix[w]=len(pts); pts.append(w)
P=np.array([[ix[act(m,v)] for v in pts] for m in ms],dtype=np.int16)
pinv=np.argsort(P,axis=1)
masks=[mask]; ix={np.packbits(mask).tobytes():0}; rows=[]
for v in masks:
    row=[]
    for p in pinv:
        w=v[p]; key=np.packbits(w).tobytes()
        if key not in ix: ix[key]=len(masks); masks.append(w)
        row.append(ix[key])
    rows.append(row)
assert (len(pts),len(masks))==(1755,2304)
n=4060; Y=1756; I=np.arange(n,dtype=np.int16)
S=np.column_stack((np.zeros(4,dtype=np.int16),1+P,Y+np.array(rows,dtype=np.int16).T))
def word(s,G):
    u=I
    for i in s: u=G[int(i)][u]
    return u
def powers(x):
    pp=[I,x]
    while not np.array_equal(pp[-1],I):
        pp.append(x[pp[-1]])
        assert len(pp)<130
    return pp
ap=powers(word("1123",S))
reps=np.flatnonzero(np.min(ap[:-1],axis=0)==I)
assert len(ap)==14 and len(trep)==len(reps)
t=I.copy()
for p in ap[:-1]: t[p[reps]]=p[trep]
assert t[0]==2039 and np.array_equal(np.sort(t),I)
G=np.vstack((S,t))
HS,GS=35942400,145926144000
assert HS*n==GS

def trans(gens,r,lo,hi,sign):
    F=np.empty((hi-lo,n),dtype=np.int16); F[r-lo]=I
    seen={r}; todo=[r]; bits=np.zeros(hi-lo,dtype=np.int8)
    for v in todo:
        for i,p in enumerate(gens):
            w=int(p[v])
            assert lo<=w<hi
            if w not in seen:
                seen.add(w); todo.append(w); F[w-lo]=p[F[v-lo]]
                bits[w-lo]=bits[v-lo]^sign[i]
    assert len(todo)==hi-lo
    U=np.empty_like(F)
    U[np.arange(len(F))[:,None],F]=I
    return F,U,bits

rng=np.random.default_rng(374)
def pair_stab(r,lo,hi):
    bits=[0,1,0,0]
    F,U,fb=trans(S,r,lo,hi,bits)
    lim=HS//(hi-lo)
    K=np.empty((lim,n),dtype=np.int16); K[0]=I
    kb=np.zeros(lim,dtype=np.int8)
    tag=rng.choice(np.arange(1,Y),14,replace=False)
    kt={I[tag].tobytes():0}; ng=1; kg=[]
    for attempt in range(160):
        v=int(rng.integers(lo,hi)); j=int(rng.integers(4)); w=S[j,v]
        q=U[w-lo,S[j,F[v-lo]]]; bit=int(fb[w-lo]^bits[j]^fb[v-lo])
        h=kt.get(q[tag].tobytes())
        if h is not None:
            assert np.array_equal(K[h],q) and kb[h]==bit
            continue
        kg.append((q,bit))
        a=0
        while a<ng:
            for p,pbit in kg:
                key=p[K[a,tag]].tobytes()
                b=kt.get(key)
                if b is None:
                    assert ng<lim
                    kt[key]=ng; K[ng]=p[K[a]]; kb[ng]=kb[a]^pbit; ng+=1
                else:
                    assert kb[b]==(kb[a]^pbit) and np.array_equal(K[b],p[K[a]])
            a+=1
        if ng==lim: break
    assert ng==lim
    base=[]; survive=np.ones(ng,bool)
    for b in tag:
        if np.count_nonzero(survive)==1: break
        base.append(int(b)); survive &= K[:,b]==b
    assert np.count_nonzero(survive)==1
    return F,U,fb,K,kb,tag,kt,base

X=pair_stab(1,1,Y)
F,U,fb,K,kb,tag,kt,baseK=X
HB=[1]+baseK
GB=[0]+HB
def siftH(p):
    z=int(p[1])-1
    assert 0<=z<len(F)
    q=U[z,p]
    h=kt[q[tag].tobytes()]
    assert np.array_equal(K[h],q)
    return int(kb[h]^fb[z])
for v in range(1,Y):
    for j,p in enumerate(S):
        q=U[p[v]-1,p[F[v-1]]]
        h=kt[q[tag].tobytes()]
        assert np.array_equal(q,K[h]) and kb[h]==(fb[p[v]-1]^fb[v-1]^(j==1))
T,V,tbits=trans(G,0,0,n,[0,1,0,0,2])
extends={0,1}
for v in range(n):
    for j,p in enumerate(G):
        w=p[v]; q=V[w,p[T[v]]]
        h=siftH(q)
        e=int(tbits[v]^tbits[w]^[0,1,0,0,2][j])
        extends={b for b in extends if ((e&1)^((e>>1)*b))==h}
log("certified group order, subdegrees, base, extensions of H-sign to G:",
    n*len(F)*len(K),[1,len(F),len(masks)],GB,extends)
assert not extends
adj=(V>=1)&(V<Y)
assert np.array_equal(adj,adj.T)
for p in G: assert np.array_equal(adj,adj[np.ix_(p,p)])
del masks

# Return all pairs (i,k) for which column[k] = target[i].
def pairs(column,target):
    order=np.argsort(column)
    counts=np.bincount(column,minlength=n)
    c=counts[target]
    off=(np.cumsum(counts)-counts)[target]
    ii=np.repeat(np.arange(len(target)),c)
    kk=order[np.repeat(off-(np.cumsum(c)-c),c)+np.arange(len(ii))]
    return ii,kk

def hconj(x,y,first=False):
    a=I[1:Y]
    ii,kk=pairs(K[:,x[1]],U[np.arange(len(F)),y[a]])
    for b in baseK:
        ok=F[ii,K[kk,x[b]]]==y[F[ii,K[kk,b]]]
        ii,kk=ii[ok],kk[ok]
    return len(ii)

words=[
("131011322112222031310332",6),("221330200003112110231003",8),
("131011322112222031310332",4),("221330200003112110231003",4),
("313200221202223333112002",2),("221202211133011021213310",1),
("010310021011132130122213",3),("131011322112222031310332",3),
("301002233002322131113332",15),("301002233002322131113332",5),
("011332223233102222011310",2),("131011322112222031310332",2),
("313200221202223333112002",1),("221330200003112110231003",2),
("221330200003112110231003",6),("233221212213132301111213",1),
("123003323130023303321202",1),("011332223233102222011310",1),
("131011322112222031310332",1),("010310021011132130122213",1),
("010310021011132130122213",5),("233212211002132233230303",1),
("221330200003112110231003",1),("221330200003112110231003",3),
("113221013330212122230133",1),("113221013330212122230133",3),
("301002233002322131113332",1),("301002233002322131113332",3)]
def hkey(x):
    pp=powers(x); o=len(pp)-1
    return (siftH(x),o,tuple((np.count_nonzero(p==I),np.count_nonzero(p[1:Y]==I[1:Y]))
                              for i,p in enumerate(pp[1:],1) if o%i==0 and i<o))
hh=[I]; hc=[HS]; buckets=defaultdict(list); buckets[hkey(I)].append(0)
for s,e in words:
    x=powers(word(s,S))[e]
    key=hkey(x)
    assert all(not hconj(hh[i],x) for i in buckets[key])
    buckets[key].append(len(hh)); hh.append(x); hc.append(hconj(x,x))
assert all(c and HS%c==0 for c in hc) and sum(HS//c for c in hc)==HS
assert sum(HS//c for c,x in zip(hc,hh) if siftH(x))==HS//2

hit=[]; used=set()
for i,x in enumerate(hh):
    if i in used: continue
    fixed=np.flatnonzero(x==I)
    ids=Counter()
    for v in fixed if i else [0]:
        z=V[v,x[T[v]]]
        b=buckets[hkey(z)]
        jj=b if len(b)==1 else [j for j in b if hconj(hh[j],z)]
        assert len(jj)==1
        ids[jj[0]]+=1
    if not i: ids[0]=n
    assert not used.intersection(ids)
    used.update(ids)
    cc={hc[j]*mult for j,mult in ids.items()}
    assert len(cc)==1
    c=cc.pop(); assert GS%c==0
    only=all(siftH(hh[j]) for j in ids)
    hit.append((len(powers(x))-1,c,len(fixed),only,tuple(ids)))
    print("HIT order,centralizer,pi,outer-only,H-class indices:",hit[-1],flush=True)
assert used==set(range(len(hh)))
hitmass=sum(GS//c for o,c,f,out,js in hit)
D=GS-hitmass
assert sum((GS//c)*f for o,c,f,out,js in hit)==GS
assert sum((GS//c)*f*f for o,c,f,out,js in hit)==3*GS
rec=sum(GS//c for o,c,f,out,js in hit if out)
log("D, fraction, strict-comparison difference, outer-only mass and fraction:",
    D,Fraction(D,GS),325*D-89*GS,rec,Fraction(rec,GS))

# Derangement classes, classified independently in the faithful permutation group.
# A local signature records equality/adjacency/nonadjacency to the successive
# powers of x. It prunes the search but never decides conjugacy.
def signature(pp):
    o=len(pp)-1
    v=np.zeros(n,dtype=np.int64)
    assert o//2<=38
    for p in pp[1:o//2+1]:
        v=3*v+np.where(p==I,0,np.where(adj[I,p],1,2))
    vals,c=np.unique(v,return_counts=True)
    return (o,tuple(zip(vals.tolist(),c.tolist()))),v

stab={1:X}
def prep(pp,key,local):
    o=key[0]
    # Choose the least frequent local signature with two adjacent orbit points.
    for num,count in sorted(key[1],key=lambda z:z[1]):
        v=int(np.flatnonzero(local==num)[0])
        es=[i for i in range(1,o) if adj[v,pp[i][v]]]
        if es: break
    if es: e,r=es[0],1
    else:
        num=min(key[1],key=lambda z:z[1])[0]
        v=int(np.flatnonzero(local==num)[0]); e,r=1,Y
        if Y not in stab: stab[Y]=pair_stab(Y,Y,n)
    f,u,_,k,*_=stab[r]
    z=int(V[v,pp[e][v]])-r
    reb=T[v,f[z]]; ireb=u[z,V[v]]
    x=ireb[pp[1][reb]]
    orb=[int(ireb[p[v]]) for p in pp]
    assert orb[0]==0 and orb[e]==r
    js=[j for j in range(1,o) if orb[j] not in (0,r)]
    js.sort(key=lambda j:len(np.unique(k[:,orb[j]])),reverse=True)
    if not js: js=[0]
    return x,r,num,e,orb,js

def transport(pre,yy,local,one):
    x,r,num,e,orb,js=pre; y=yy[1]
    f,u,_,k,*_=stab[r]
    ww=np.flatnonzero(local==num)
    total=0
    for pos in range(0,len(ww),64):
        w=ww[pos:pos+64]
        z=V[w,yy[e][w]].astype(int)-r
        assert np.all((0<=z)&(z<len(f)))
        j=js[0]; target=u[z,V[w,yy[j][w]]]
        ii,kk=pairs(k[:,orb[j]],target)
        for j in js[1:]:
            target=u[z,V[w,yy[j][w]]]
            ok=k[kk,orb[j]]==target[ii]
            ii,kk=ii[ok],kk[ok]
            if not len(ii): break
        ww0,zz=w[ii],z[ii]
        for b in GB:
            left=T[ww0,f[zz,k[kk,x[b]]]]
            right=y[T[ww0,f[zz,k[kk,b]]]]
            ok=left==right
            ww0,zz,kk=ww0[ok],zz[ok],kk[ok]
            if not len(kk): break
        total+=len(kk)
        if one and total: break
    return total

rng=np.random.default_rng(2424)
miss=defaultdict(list); zero=[]; tally=0; tries=Counter()
for trial in range(15000):
    s="".join(map(str,rng.integers(5,size=int(rng.integers(12,40))).tolist()))
    u=word(s,G); pp=powers(u); m=len(pp)-1
    for e in range(1,m):
        x=pp[e]
        if np.any(x==I): continue
        o=m//gcd(e,m)
        yy=[pp[(e*j)%m] for j in range(o+1)]
        key,local=signature(yy)
        tries[key]+=1
        if tries[key]>10 and tries[key]%(16 if trial<1000 else 64): continue
        if any(transport(pre,yy,local,True) for pre in miss[key]): continue
        pre=prep(yy,key,local)
        c=transport(pre,yy,local,False)
        assert c>0 and GS%c==0 and c%o==0
        size=GS//c; tally+=size; assert tally<=D
        miss[key].append(pre); zero.append((o,c,size,s,e))
        log("ZERO order,centralizer,size,word,exponent; remaining",zero[-1],D-tally)
        if tally==D: break
    if tally==D or time.monotonic()-start>275: break
log("final tally",tally,"required",D,"trial",trial,"complete",tally==D)
if tally==D:
    log("degree, mean, norm, #classes, zero (order,centralizer) multiset:",
        n,1,3,len(hit)+len(zero),sorted((o,c) for o,c,size,s,e in zero))
    log("outer-only (order,centralizer,pi,H-class indices):",
        [(o,c,f,js) for o,c,f,b,js in hit if b])
```
