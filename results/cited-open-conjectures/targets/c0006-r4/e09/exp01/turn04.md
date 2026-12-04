```python
import base64, itertools, math, time, zlib
from pysat.formula import IDPool
from pysat.solvers import Solver

packed = """c-keCF^U^O5JlJE#DP!XWN%^x<<OvlpE(!IDZHrzrwxtc4utXMn#J-7d;*_9653q5FypFv(c^zUGyRz9jg8Ce{oUQC!e&cyAWGZ4yuOV|VY4MU5T#8_CMF~YqO``OF(Ek+rFABq3CV#dZ7>;3NDf44yQk&uO&m87$F1Z*lr}M$n2;QZ(i)S-gycY!)|qrBBnP6j!DKKYIS{4oe=iSVRM>1u4n%3YBSuGzju;&=I%0HO9?~cgMwJ|h(i%@`JcZ;yl-8MaCL{-<w84u8FCsY*rR^>p_rh^69QVR;FC3T2#DwHPl-8IuCL{-<w9ce6Avq9b{NBrb9ygJ{cP0m-wEdM2aODGB`2bfwz?Bd1yu3@JL>N_aAWEB_mv3p52%}04L}`tuG@e3oAWG{@IunuuQQF`|gBOt;h|=~qjBXg+FuGxM!{}vsUw1l?cRG^;QO2EKzSo@&<ekpsK$LN(m(O*l19_)2IS^&s>6&yVBnP65JH7m^I~~Y7oymbHZTEAnUn&vDt>i$IHZhr)kQ|888k5F^<Uo|xnRF&32copWWH2E)5T)&Zt@QyC@c}A15T)%N*AHow2%}04L}}CG`Xh}JVN}V1D6R37##2ZRL}{H#XF_ryN*lar@FJ1}QQH21(E+0aMhA=z7|j^X7|j^X7|j^X7|j^X7|j^X7|rXKG)ja~B?qFk&ZILTIS{3ddHt70i7=|<K$NyWVRXXigwYA36GrFtV;UvGsFDLw+H_w3q){S_Dmf6Pwe$KljS^v0$$==XGwDo74n%3=ysl}K2%}04RQL~Zk6V)"""
raw=zlib.decompress(base64.b85decode(packed))
words=[(int.from_bytes(raw[i:i+5],"little"),int.from_bytes(raw[i+5:i+7],"little"))
       for i in range(0,len(raw),7)]
assert len(words)==285
pairs=list(itertools.combinations(range(28),2))

def build(h):
    p=IDPool(); new=p.id; F=[]
    def unary(x,lim):
        if len(x)==1:return x
        m=len(x)//2
        a,b=unary(x[:m],lim),unary(x[m:],lim)
        z=[new() for _ in range(min(lim,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 0<k<=len(z):
                    F.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[z[k-1]])
                if k<len(z):
                    F.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-z[k]])
        return z

    E={}
    for i,j in pairs:E[i,j]=E[j,i]=new()
    slack=[]
    for i in range(28):
        z=unary([E[i,j] for j in range(28) if j!=i],16)
        F.extend([[z[6+(i<h)]],[-z[7 if i==h else 15]]])
        if i!=h:slack+=z[7:15]
    D=unary(slack,9);F.append([-D[8]])

    # Q[r][i,j] iff a left-first r-edge blue traversal ends on this edge.
    Q=[{}, {k:E[k] for k in pairs}]
    for r in range(1,5):
        nxt={}
        for u in range(28):
            seen=None
            for key in ([(i,u) for i in range(u)] if r%2 else
                        [(u,j) for j in reversed(range(u+1,28))]):
                if seen is not None:
                    if r==4:F.append([-seen,-E[key]])
                    else:
                        z=new();nxt[key]=z
                        F.extend([[-seen,-E[key],z],[-z,seen],[-z,E[key]]])
                if key in Q[r]:
                    a=Q[r][key]
                    if seen is None:seen=a
                    else:
                        z=new()
                        F.extend([[-seen,z],[-a,z],[-z,seen,a]])
                        seen=z
        Q.append(nxt)

    # A blue edge's maximum r occupies one terminal slot. D+2M=8,
    # where M counts unoccupied slots among the 27+26+25+24 possible.
    slots={}; labels={}
    for k in pairs:
        i,j=k
        choices=[]
        for r in range(1,5):
            if k not in Q[r]:continue
            z=new();labels[r,k]=z;choices.append(z)
            F.append([-z,Q[r][k]])
            for s in range(r+1,5):
                if k in Q[s]:F.append([-z,-Q[s][k]])
            slots.setdefault((r,j if r%2 else i),[]).append(z)
        F.append([-E[k],*choices])
    assert len(slots)==102
    missing=[]
    for (r,u),ls in slots.items():
        z=new();missing.append(z);F.append([z,*ls])
        F.extend([[-z,-a] for a in ls])
        F.extend([[-a,-b] for a,b in itertools.combinations(ls,2)])
    M=unary(missing,5);F.append([-M[(8-h)//2]])
    for m in range(1,5):F.append([-M[m-1],-D[8-2*m]])
    # Binary propagation of the strict length increase on an inward extension.
    for (r,(i,j)),a in labels.items():
        for k in ([(x,j) for x in range(i+1,j)] if r%2 else
                  [(i,x) for x in range(i+1,j)]):
            for s in range(1,r):
                if (s,k) in labels:F.append([-a,-labels[s,k]])

    P={k:-E[k] for k in pairs}
    for r in range(2,5):
        nxt={}
        for i in range(28):
            for j in range(i+r,27):
                z=new();nxt[i,j]=z
                for a in range(i+r-1,j):F.append([-P[i,a],E[a,j],z])
        P=nxt
    for (i,j),z in P.items():
        for f in range(j+1,28):F.append([-z,E[j,f],E[i,f]])

    seq=[*range(h+1,28),*range(h)]
    choices=[(w,m,new()) for w,m in words if m&((2<<h)-1)]
    F.append([s for w,m,s in choices])
    W=[[new() for _ in range(4)] for _ in range(20)]
    for k,row in enumerate(W):
        for r,a in enumerate(row):
            supporting=[s for w,m,s in choices if (w>>(2*k))&3==r]
            F.append([-a,*supporting])
            F.extend([[-s,a] for s in supporting])
        F.extend([[-a,-b] for a,b in itertools.combinations(row,2)])
    S=[{b:new() for b in range(max(0,i-20),min(7,i)+1)} for i in range(28)]
    F.append([S[0][0]])
    for i,j in enumerate(seq):
        e=E[h,j]
        for b,z in S[i].items():
            for lit,nb in ((-e,b+1),(e,b)):
                F.append([-z,lit]+([S[i+1][nb]] if nb in S[i+1] else []))
    for b,y in S[27-h].items():
        t=h-7+b
        for w,m,s in choices:
            if t<0 or not(m&(1<<t)):F.append([-y,-s])
    R=[[new() for _ in range(4)] for i in seq]
    for i,j in enumerate(seq):
        for b,z in S[i].items():
            if i-b<20:
                for r in range(4):F.append([-z,E[h,j],-W[i-b][r],R[i][r]])
    for i,j in itertools.combinations(range(27),2):
        for a in range(4):
            for b in range(a+1):F.append([-R[i][a],-R[j][b],E[seq[i],seq[j]]])
    return F,E,choices

def verify(model,E):
    blue=set(x for x in model if x>0)
    rc=ap=0
    for a,b,c,d,e,f in itertools.combinations(range(28),6):
        rc+=all(E[i,j] not in blue for i,j in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        ap+=all(E[i,j] in blue for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    mask=sum(1<<i for i,k in enumerate(pairs) if E[k] not in blue)
    return math.comb(28,6),rc,ap,hex(mask)

for h in (8,7,0,6,1,5,2,4,3):
    start=time.monotonic()
    F,E,choices=build(h)
    with Solver(name="cadical195",bootstrap_with=F) as s:
        ans=None
        while ans is None and time.monotonic()-start<13:
            s.conf_budget(10000);ans=s.solve_limited()
        excluded=[]
        if ans is None:
            # Reuse learned clauses; every successful UNSAT here excludes
            # this word for all its legal splits and all free-edge choices.
            for w,m,z in choices:
                if time.monotonic()-start>27:break
                s.conf_budget(3500);a=s.solve_limited(assumptions=[z])
                if a is False:excluded.append(w);s.add_clause([-z])
                if a is True:ans=True;break
            if len(excluded)==len(choices):ans=False
        print("first full",h+1,"joint result",ans,"excluded individually",len(excluded),
              "of",len(choices),"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(time.monotonic()-start,2),flush=True)
        if ans is True:
            result=verify(s.get_model(),E)
            print("tuples,red cycles,blue paths,red mask:",result,flush=True)
            assert result[1:3]==(0,0)
            break
```
