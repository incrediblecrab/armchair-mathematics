```python
import base64, zlib, hashlib, itertools, math, time
from collections import Counter
import numpy as np

raw=zlib.decompress(base64.b85decode("c-l44uWkZC7zFT{kNe}Wya1+14D!sGl3)-O7z74E>VSmDAUT8J1!zK24|NwrTMR+eVGyUPP9fOcZ&%GPGndWo#dFM1BEtj;Fy&B2ik@Tv7kVtj<EZ!u%~3WML)o%|M?2tCrvqN-F%Bpc1>LllrJMss;;@ikCS%4daezltn+e+5?Ci;kvo;lO0l7{CIt<w293Hiz##*NbC<YH~d9qDTdq)p9<!o|hn^&n|-k!6|%=|!u72nvW!PR{Fj})krzsSW`lzul#bYS8=lE}q9HPJ|Z;wPj#Muh"))
assert hashlib.sha256(raw).hexdigest()=="4ab6285bfea712341477ad9a16d5fde1c78fd66899897b819d70f579a2b83592"
cores=[]
pos=0
while pos<len(raw):
    d=raw[pos]; pos+=1
    extra=np.frombuffer(raw[pos:pos+2*(10-d)],dtype='<u2').astype(int).tolist()
    pos+=2*(10-d)
    cores.append((d,[3**i for i in range(d)]+[0]+extra))
idx=np.arange(2187)
add=np.zeros((2187,2187),dtype=np.int16)
neg=np.zeros(2187,dtype=np.int16)
for p in (1,3,9,27,81,243,729):
    u=idx//p%3
    add+=(p*((u[:,None]+u)%3)).astype(np.int16)
    neg+=(p*((-u)%3)).astype(np.int16)
def layer(d,P):
    n=3**d
    dp=np.zeros(n,dtype=np.int32); dp[0]=1
    for x in P*2:
        dp |= dp[add[neg[x],:n]]<<1
    assert not dp[0]&(1<<15)
    return dp
def bits(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
def indices(m):
    while m:
        bit=m&-m;yield bit.bit_length()-1;m^=bit
def isum(xs):
    s=0
    for x in xs:s=int(add[s,x])
    return s
def certificate(P,W):
    dp=np.zeros((16,2187),dtype=np.int64);dp[0,0]=1
    for x in P*2+list(W):
        dp[1:]+=dp[:-1,add[neg[x]]]
    return int(dp[15,0])

def fullrank(P,dp,number):
    negH=[(dp[neg]&(1<<(15-j)))==0 for j in range(5)]
    # For j=0 the direct test is already done.
    hs=np.flatnonzero((dp&(1<<14))==0)
    discard=Counter();nodes=Counter();end=time.monotonic()+15
    for ii,h in enumerate(hs):
        if time.monotonic()>end:
            return ("partial",ii,len(hs),discard,nodes)
        F=[None]+[negH[j] & ((dp[add[h,neg]]&(1<<(14-j)))==0) for j in (1,2,3)]
        if any(np.count_nonzero(F[j])<8-j for j in (1,2,3)):
            discard['size']+=1;continue
        vs=np.flatnonzero(F[1])
        nbr={int(x):bits(F[2][add[x,vs]]) for x in vs}
        tri={}
        goal=int(add[h,isum(P)]) # sum W=h-2 sum P
        def rec(t,B,chosen,s):
            nodes[t]+=1
            if B.bit_count()<7-t:return
            if t==6:
                x=int(add[goal,neg[s]])
                k=int(np.searchsorted(vs,x))
                if B>>k&1:
                    W=chosen+(x,)
                    n=certificate(P,W)
                    print("SURVIVOR",number,P,W,"N15",n,flush=True)
                    assert n==0
                return
            while B.bit_count()>=7-t:
                b=B&-B;B^=b
                x=int(vs[b.bit_length()-1])
                z=B&nbr[x]
                for y in chosen:
                    a=int(add[x,y])
                    if a not in tri:tri[a]=bits(F[3][add[a,vs]])
                    z&=tri[a]
                    if z.bit_count()<6-t:break
                if z.bit_count()>=6-t:rec(t+1,z,chosen+(x,),int(add[s,x]))
        rec(0,(1<<len(vs))-1,(),0)
        discard['searched']+=1
    return ("complete",len(hs),discard,nodes)

from functools import lru_cache
@lru_cache(None)
def profiles(c):
    n=3**c
    ix=np.arange(n)
    if c==1:
        maps=[list(ix),list(neg[:n])]
    else:
        maps=[add[(ix%3)[:,None],np.zeros(1,dtype=int)].ravel()] if False else []
        for a,b in itertools.permutations(range(1,n),2):
            if b==neg[a]:continue
            av=[0,a,int(neg[a])];bv=[0,b,int(neg[b])]
            maps.append([int(add[av[i%3],bv[i//3]]) for i in ix])
    seen=set();reps=[]
    for q in itertools.combinations_with_replacement(range(n),7):
        if q in seen:continue
        seen.update(tuple(sorted(f[x] for x in q)) for f in maps)
        subs=np.zeros(128,dtype=int)
        for i,x in enumerate(q): subs[1<<i:2<<i]=add[subs[:1<<i],x]
        byj=[[] for j in range(8)]
        req=[0]*8
        for mask in range(1,128):
            if subs[mask]==0:
                byj[mask.bit_count()].append(mask)
        for j in range(1,8):
            masks=set(byj[j])
            for t in range(128):
                if t.bit_count()==j-1 or t.bit_count()==j+1:
                    req[j]=max(req[j],sum((t^(1<<i)) in masks for i in range(7)))
        reps.append((q,req,[len(x) for x in byj]))
    return reps

for i,(d,P) in enumerate(cores):
    dp=layer(d,P)
    holes=[int(np.count_nonzero((dp&(1<<(15-j)))==0)) for j in range(8)]
    if d==7:
        print(i,d,holes,fullrank(P,dp,i),flush=True)
    else:
        qlist=[q for q,req,cnt in profiles(7-d) if all(a<=b for a,b in zip(req,holes))]
        print(i,d,holes,"quotient profiles",len(qlist),"of",len(profiles(7-d)),
              "examples",qlist[:2],flush=True)
```
