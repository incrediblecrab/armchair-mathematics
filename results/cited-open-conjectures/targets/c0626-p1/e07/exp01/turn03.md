```python
import base64, zlib, hashlib, itertools, math
from collections import Counter
import numpy as np

raw=zlib.decompress(base64.b85decode("c-l44uWkZC7zFT{kNe}Wya1+14D!sGl3)-O7z74E>VSmDAUT8J1!zK24|NwrTMR+eVGyUPP9fOcZ&%GPGndWo#dFM1BEtj;Fy&B2ik@Tv7kVtj<EZ!u%~3WML)o%|M?2tCrvqN-F%Bpc1>LllrJMss;;@ikCS%4daezltn+e+5?Ci;kvo;lO0l7{CIt<w293Hiz##*NbC<YH~d9qDTdq)p9<!o|hn^&n|-k!6|%=|!u72nvW!PR{Fj})krzsSW`lzul#bYS8=lE}q9HPJ|Z;wPj#Muh"))
assert hashlib.sha256(raw).hexdigest()=="4ab6285bfea712341477ad9a16d5fde1c78fd66899897b819d70f579a2b83592"
rows=[]
off=0
while off<len(raw):
    d=raw[off];off+=1
    e=np.frombuffer(raw[off:off+2*(10-d)],dtype="<u2").tolist();off+=2*(10-d)
    rows.append((d,[3**i for i in range(d)]+[0]+e))
pw=3**np.arange(7)
V=(np.arange(2187)[:,None]//pw)%3
neg=((-V)%3)@pw
def plus(x,y):
    return ((V[x]+V[y])%3)@pw

# Independently count the layers by all 3^11 occupancies, not by subset DP.
a=(np.arange(3**11)[:,None]//(3**np.arange(11)))%3
length=a.sum(axis=1)
weight=1<<(a==1).sum(axis=1)
layer_mass=[math.comb(22,i) for i in range(23)]
patterns={}
for d,N in [(5,9),(6,3)]:
    # All sorted quotient profiles, without quotient symmetry reduction.
    pats=[]
    for q in itertools.combinations_with_replacement(range(N),7):
        sums=np.array([0])
        for x in q:
            sums=np.r_[sums,plus(sums,x)]
        count=[0]*8
        for t in range(128):
            byj=Counter((t^(1<<i)).bit_count() for i in range(7) if sums[t^(1<<i)]==0)
            for j,k in byj.items():count[j]=max(count[j],k)
        pats.append(count)
    patterns[d]=np.array(pats)

audit=Counter()
for i,(d,P) in enumerate(rows):
    n=3**d
    code=length*n+((a@V[P]%3)@pw)
    coeff=np.zeros(23*n,dtype=np.int64)
    np.add.at(coeff,code,weight)
    coeff=coeff.reshape(23,n)
    assert coeff.sum(axis=1).tolist()==layer_mass and coeff[15,0]==0
    holes=np.array([(coeff[15-j]==0).sum() for j in range(8)])
    if d<7:
        rem=np.all(patterns[d][:,1:]<=holes[1:],axis=1).sum()
        assert rem==0
        audit[d]+=len(patterns[d])
        continue
    hs=np.flatnonzero(coeff[14]==0);cases=[]
    for h in hs:
        F=[None]+[(coeff[15-j,neg]==0)&(coeff[14-j,plus(h,neg)]==0) for j in (1,2,3)]
        if any(f.sum()<8-j for j,f in enumerate(F[1:],1)):continue
        vs=np.flatnonzero(F[1])
        edge=F[2][plus(vs[:,None],vs[None,:])]
        np.fill_diagonal(edge,False)
        # Any seven-set needs a first vertex with at least six later neighbors.
        mx=int(np.triu(edge,1).sum(axis=1).max())
        assert mx<6
        cases.append((int(h),len(vs),mx))
    print("fullrank extras",P[8:],"h count",len(hs),"residual (h,vertices,max later degree)",cases)
print("lower-rank core x unreduced quotient profiles eliminated",dict(audit))

# Sharp control, using an independent indexed one-term-at-a-time recurrence.
U=[0]*7+[int(x) for x in pw[:4]]
W=[0]+[int(x+y) for x in pw[4:] for y in (0,1)]
S=U*2+W
assert len(S)==29 and len(set(W))==7 and sum(v%2 for v in Counter(S).values())==7
dp=np.zeros((16,2187),dtype=np.int64);dp[0,0]=1
for x in S:
    dp[1:]+=dp[:-1,plus(neg[x],np.arange(2187))]
assert dp[15].sum()==math.comb(29,15) and dp[15,0]==1
print("sharp control U,W",U,W,"indexed N15",dp[15,0],"all indexed 15-sets",dp[15].sum())
```
