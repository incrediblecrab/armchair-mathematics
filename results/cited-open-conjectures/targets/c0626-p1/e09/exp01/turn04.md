```python
import base64,zlib,itertools as I
from collections import Counter
import numpy as np

def load(d,s):
    e=np.frombuffer(zlib.decompress(base64.b85decode(s)),dtype='<u2').reshape(-1,8-d)
    return [(0,*(3**i for i in range(d)),*map(int,r)) for r in e]
s6="c-nJd3S!D&3}UKd2x3~#^qJukkR1TT6+nIxV+P}TplmsiznAed!&8RO3=BZ_RG=O)pu8`TE(P*Efa;b5)y0F<0!^`Cy2g~ic#UZ-kp2Wzw*@F31ymOXr0sxsGZ5zi)m;SQB|tTMfI8cN>I#77Xfmv4S_c#Z02!1fQ2"
s7="c-p(k^o`Aeg_om=LzX>>ql*IoChG&!"
def geom(d):
    p=3**np.arange(d); V=np.arange(3**d)[:,None]//p%3
    A=np.zeros((len(V),len(V)),np.int16)
    for i,w in enumerate(p):
        c=V[:,i].astype(np.int16); A+=(c[:,None]+c)%3*np.int16(w)
    return A,(-V%3@p).astype(np.int16),V,p
def layers(u,A,N):
    R=np.zeros((19,len(N)),bool); R[0,0]=1
    for i,x in enumerate(u+u): R[1:i+2]|=R[:i+1,A[N[x]]]
    return R
def single(u,A,N):
    B=np.ones(len(N),bool)
    for a,b in I.combinations(set(u),2): B[N[A[a,b]]]=0
    if len(set(u))<9:
        for x,m in Counter(u).items():
            if m==1: B[x]=0
    return B

# Coordinate permutations preserving the marked barycentric columns also
# preserve the paired core. An affine point -h normalizes the total h.
def hreps(u,d,hs,V,p,N):
    C=V[list(u[d+1:])]
    E=np.column_stack(((1-C.sum(1))%3,C)).T
    groups={}
    for i,r in enumerate(E): groups.setdefault(tuple(r),[]).append(i)
    B=np.column_stack(((1-V.sum(1))%3,V))[N[hs]]
    for g in groups.values(): B[:,g]=np.sort(B[:,g],axis=1)
    return np.unique(N[B[:,1:]@p],return_counts=True)
def qbound(v):
    M=np.zeros((12,3),int); M[0,0]=1; used=0
    for x,m in enumerate(v):
        old=M.copy()
        for t in range(1,m+1):
            b=max(m-t+1,t+1) if t<m else 1
            L=np.roll(old[:used+1],x*t%3,axis=1)
            np.maximum(M[t:t+used+1],np.where(L,np.maximum(b,L),0),out=M[t:t+used+1])
        used+=m
    return M

for d,s in [(6,s6),(7,s7)]:
    A,N,V,p=geom(d); H=len(N); U=load(d,s)
    print("dimension",d,flush=True)
    total=Counter()
    for i,u in enumerate(U):
        R=layers(u,A,N); good=single(u,A,N)
        if d==7:
            reps,wt=hreps(u,d,np.flatnonzero(~R[14]),V,p,N)
            vals=[]
            for h in reps:
                T=~(R[15:9:-1,N]|R[14:8:-1,A[h,N]])
                vals.append(int(T[5].sum()))
            print(i,"h normal forms",len(reps),"stratified |A5|",
                  np.percentile(vals,[0,25,50,75,100]).astype(int).tolist(),
                  "central holes two smallest",sorted(zip(vals,map(int,reps)))[:2],flush=True)
            continue
        profiles=[]
        for a in range(12):
            for b in range(12-a):
                c=11-a-b
                if b>c: continue
                v=(a,b,c); M=qbound(v)
                if np.any(M[:,0]>H-R[15:3:-1].sum(1)): continue
                profiles.append((v,M,(b-c)%3))
        if not profiles: continue
        reps0,wt=hreps(u,d,np.flatnonzero(~R[14]),V,p,N)
        out=[]
        for v,M,hq in profiles:
            # For nonzero quotient total, shear sets the H coordinate to zero.
            hs=[0] if hq else reps0
            tally=0
            for h in hs:
                T=np.ones((12,3,H),bool)
                T[:,0]&=~R[15:3:-1,N]
                T[:,hq]&=~R[14:2:-1,A[h,N]]
                T[1,0]&=good
                # Complementary singleton sets have sum w=h-sigma(U^2).
                su=0
                for x in u: su=A[su,x]
                w=A[h,su]
                T &= T[::-1,(hq-np.arange(3))%3][:,:,A[w,N]].copy()
                if np.all(T.sum(2)>=M): tally+=1
            if tally: out.append((v,tally,hq))
        if out:
            print(i,u,"profiles",len(out),"hq=0 (profile,#h)",[(v,t) for v,t,q in out if not q],
                  "hq!=0",[v for v,t,q in out if q],flush=True)
        for v,t,q in out: total["nonzero" if q else "zero"]+=t
    if total: print("dimension-six residual normalized cases",total,flush=True)
```\
