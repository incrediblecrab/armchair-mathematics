```python
from collections import Counter
from functools import cache, lru_cache
from math import comb, prod
import networkx as nx
import numpy as np
from sympy import totient

trades = [
("15a",15,"1813:1 1831:-1 1840:1 1864:-2 1881:2 2223:-1 2245:-2 2334:2 2521:-1 2656:1 2692:2 2780:3 2853:1 2862:-1 2873:-1 3016:3 3058:1 3156:1 3169:-1 3231:1 3235:-1 3286:-1 3631:-1 3705:1 3817:2 3896:-2 3928:-1 3984:-1 4133:1 4236:-1 4392:-1 4435:-1 4524:-1 4528:1 4606:2 4768:-2 4897:2 4969:-1 4990:-2 5045:1 5207:-1 5237:1 5321:1 5325:1 5361:-1 5470:-1 5832:1 6062:2 6314:1 6325:-3 6418:-1 6490:-1 6493:1 6496:1 6597:1 6690:-1 6817:-1 6938:-2 6982:-1 7097:1 7112:-1 7200:1 7346:-2 7401:1"),
("15b",15,"1797:1 1804:-1 1828:-1 1840:1 1845:1 1864:1 1885:-1 1899:1 1911:-1 1985:-1 2270:1 2283:-2 2286:-1 2325:-2 2334:2 2516:1 2692:-2 2780:-2 2792:-1 2830:1 2853:-1 2877:1 2987:1 2996:-1 3086:1 3121:1 3188:-1 3211:1 3348:-1 3391:1 3808:1 3845:-1 3942:1 4006:3 4058:2 4115:-1 4138:1 4235:1 4265:-1 4319:-2 4415:1 4519:2 4591:-1 4631:-1 4650:1 4823:-1 4847:-1 4886:1 4897:-2 4996:-1 5003:2 5013:-1 5088:1 5249:-2 5263:2 5321:1 5335:-1 5880:-1 5893:1 6119:-1 6231:-1 6402:1 6479:1 6597:1 6647:-1 6903:-2 6945:-1 7086:-1 7103:1 7168:1 7218:-1 7281:1 7459:1"),
("14-clean",14,"501:5 522:-4 533:1 534:-8 540:2 541:-3 545:2 568:-1 595:2 601:2 605:1 644:-2 690:-2 692:1 697:1 732:1 802:-3 803:3 808:-1 857:-1 927:1 937:4 943:2 958:-3 1015:5 1022:1 1027:-2 1030:-1 1105:-1 1109:-4 1112:-3 1138:-4 1164:1 1201:-2 1202:-2 1208:4 1212:1 1213:1 1226:-1 1237:-2 1245:1 1369:1 1469:2 1474:3 1480:3 1493:2 1506:1 1530:-5 1533:-2 1581:-1 1629:2 1651:2 1664:2 1668:2 1690:-3 1706:-1 1757:-1 1785:1 1786:3 1811:5 1848:1 1859:-1 1861:-3 1868:-2 1920:2 1965:-1 1979:-1 2104:-5 2274:2 2295:3 2298:1 2302:3 2309:1 2319:-4 2330:1 2377:3 2378:-3 2384:1 2397:3 2418:-4 2472:-2 2580:-3 2667:-1 2672:1 2744:5 2751:5 2790:-1 2812:-4 2827:-1 2866:2 2948:-1 2964:-7 2998:1"),
("13-clean",13,"158:1 218:6 222:8 247:-3 263:12 314:8 385:-3 387:-8 396:-3 435:9 450:-2 452:5 457:2 481:7 529:-4 530:4 534:2 540:-1 553:-1 554:-3 560:-4 567:1 578:8 584:5 602:-4 604:-4 614:-2 627:7 629:-6 641:-6 652:13 655:2 675:11 689:-2 694:1 696:-2 698:-3 719:-4 739:-5 745:4 754:-5 764:3 784:-2 798:2 810:-1 823:-3 824:-2 844:4 845:4 848:-6 851:-5 858:-12 866:-4 871:-3 873:-2 900:4 903:6 910:-1 913:-1 916:-3 932:-6 945:2 950:4 971:2 974:1 978:-13 979:6 981:-11 988:5 996:1 1003:2 1041:-7 1042:-12 1045:6 1047:6 1051:-2 1060:2 1071:-1 1073:5 1088:1 1089:-3 1091:-1 1096:-6 1107:5 1123:2 1127:-2 1130:-1 1133:4 1143:1 1146:6 1151:1 1163:-5 1174:-3 1177:1 1196:-10 1214:2 1220:5 1285:-2 1289:-4")
]

def root(G,v,par):
    return tuple(sorted(root(G,w,v) for w in G[v] if w!=par))

@cache
def parts(n,lo=1):
    return ((),) if not n else tuple((j,)+u for j in range(lo,n+1) for u in parts(n-j,j))

@lru_cache(maxsize=2048)
def open_edges(R):
    a={1:1}
    for V in R:
        b=Counter()
        for v,y in open_edges(V):
            j=v&15
            for u,x in a.items():
                b[u+v]+=x*y
                b[u+v-j+(1<<(4*j))]+=x*y
        a=b
    return tuple(a.items())

def catalogue(s):
    P=parts(s)
    index={sum(1<<(4*j) for j in z):i for i,z in enumerate(P)}
    D=[1]
    for j in range(1,s+1):
        D=[u-v for u,v in zip(D+[0]*j,[0]*j+D)]
    B=[]
    for z in P:
        a=D.copy()
        for j in z:
            for k in range(j,len(a)): a[k]+=a[k-j]
        g=comb(s,2)
        assert not any(a[g+1:])
        B.append(a[:g+1])
    B=np.array(B,dtype=np.int64)
    assert int(np.abs(B).max())*2**(s-1)<2**60
    signs=np.array([(-1)**(s-len(z)) for z in P])
    rows=[]
    for G in nx.nonisomorphic_trees(s):
        a=np.zeros(len(P),dtype=np.int64)
        for k,x in open_edges(root(G,0,-1)):
            j=k&15
            a[index[k-j+(1<<(4*j))]]+=x
        rows.append(a*signs)
    X=np.stack(rows)
    return X,X@B

p,K=1000003,8
Q=[q for q in range(2,144) if all(pow(q,j,p)!=1 for j in range(1,16))]
t=len(Q)
power=np.array([[0]*t]+[[pow((1-pow(q,j,p))%p,-1,p) for q in Q]
                          for j in range(1,16)],dtype=np.int64)

@cache
def limb(R):
    B=np.array([np.zeros(t,dtype=np.int64),np.ones(t,dtype=np.int64)])
    F=np.ones((1,t),dtype=np.int64)
    for C in R:
        U,S,V=limb(C)
        H=-U.copy()
        H[0]=S
        b=np.zeros((len(B)+len(H)-1,t),dtype=np.int64)
        for j,h in enumerate(H): b[j:j+len(B)]+=B*h
        B=b%p
        f=np.zeros((min(K+1,len(F)+len(V)-1),t),dtype=np.int64)
        for j,v in enumerate(V[:len(f)]):
            l=min(len(F),len(f)-j)
            f[j:j+l]+=F[:l]*v
        F=f%p
    size=len(B)-1
    S=(B*power[:size+1]).sum(axis=0)%p
    if size<=K: F=np.vstack((F,S))
    return B,S,F

def sig(R):
    S=limb((R,))[1]
    F=limb(R)[2]
    inv=np.zeros((K+1,t),dtype=np.int64)
    inv[0]=1
    for j in range(1,K+1):
        l=min(j,len(F)-1)
        inv[j]=-(F[1:l+1]*inv[j-l:j][::-1]).sum(axis=0)%p
    return inv*S%p

def reduce(A,nvars):
    M=np.ascontiguousarray(A%p,dtype=np.int64)
    piv=[]
    for j in range(nvars):
        r=len(piv)
        nz=np.flatnonzero(M[r:,j])
        if not len(nz): continue
        i=r+int(nz[0])
        M[[r,i]]=M[[i,r]]
        row=M[r]*pow(int(M[r,j]),-1,p)%p
        factors=M[:,j].copy()
        factors[r]=0
        M=(M-factors[:,None]*row)%p
        M[r]=row
        piv.append(j)
    return M,piv

def exact_bounds(A,y,h):
    order=np.argsort(-np.array(h),kind="stable")
    h=np.array(h,dtype=np.int64)[order]
    M,J=reduce(np.column_stack((A[:,order],y)),len(h))
    r=len(J)
    if np.any(M[r:,-1]):
        return ("inconsistent field ranks",r,r+1)
    I=[i for i in range(len(h)) if i not in J]
    rad=[1+int(h[i]) for i in I]
    sizes=prod(rad)
    # First try an exact, small, single-equation infeasibility certificate.
    for j in range(r):
        active=[i for i in I if M[j,i]]
        if prod(1+int(h[i]) for i in active)>100000: continue
        residues={0}
        for i in active:
            residues={(v+k*int(M[j,i]))%p for v in residues for k in range(1+int(h[i]))}
        needed={(int(M[j,-1])-k)%p for k in range(1+int(h[J[j]]))}
        if needed.isdisjoint(residues):
            return ("one impossible pivot row",r,len(I),sizes,j,len(active),
                    len(residues),int(M[j,-1]),int(h[J[j]]))
    if sizes>10000000: return ("free box not enumerated",r,sizes)
    C=M[:r,I]
    order=np.argsort(-np.count_nonzero(C,axis=1),kind="stable")
    count=0
    for k in range(0,sizes,32768):
        u=np.arange(k,min(k+32768,sizes),dtype=np.int64)
        vals=np.zeros((len(I),len(u)),dtype=np.int64)
        for i,w in enumerate(rad):
            vals[i]=u%w
            u//=w
        for j in order:
            good=((M[j,-1]-C[j]@vals)%p<=h[J[j]])
            vals=vals[:,good]
            if not vals.shape[1]: break
        count+=vals.shape[1]
    return ("bounded profiles",r,len(I),sizes,count)

def run(label,s,text,X,N):
    terms=dict(tuple(map(int,z.split(":"))) for z in text.split())
    def residual():
        ids=list(terms)
        return np.array([terms[i] for i in ids],dtype=object)@N[ids]
    res=residual()
    if np.any(res) or sum(terms.values()):
        correction=-sum(terms.values())
        if correction:
            ids=np.arange(len(N))
            for j,z in enumerate(res):
                ids=ids[correction*N[ids,j]==-z]
                if not len(ids): break
            if len(ids)==1:
                i=int(ids[0])
                terms[i]=terms.get(i,0)+correction
                if not terms[i]: del terms[i]
                print("exactly reconstructed coefficient at",i,"correction",correction,flush=True)
        if sum(terms.values()) or np.any(residual()):
            print(label,"transcription not certified; omitted",flush=True)
            return
    ids=sorted(terms)
    d=np.array([terms[i] for i in ids],dtype=np.int64)
    U=d@X[ids]
    if not np.any(U):
        print(label,"not specialization-only",flush=True)
        return
    arr=[]
    leaves=[]
    for i,G in enumerate(nx.nonisomorphic_trees(s)):
        if i not in terms: continue
        L=[v for v in G if G.degree(v)==1]
        opts=sorted({root(G,next(iter(G[v])),v) for v in L})
        leaves.append(len(L))
        arr.append([sig(R) for R in opts])
    m=int(d[d>0].sum())
    n=1+(2*s-1)*m
    jx=int(np.flatnonzero(U)[0])
    clean=not np.any((d.astype(object)*(np.array(leaves)-1))@N[ids])
    print("trade",label,"mass/order",m,n,"p-witness",parts(s)[jx],int(U[jx]),
          "exact j=1 zero",clean,"labeled leaf configurations",
          prod(len(v)**abs(int(a)) for a,v in zip(d,arr)),flush=True)
    rhs=(-sum(a*v[0] for a,v in zip(d,arr)))%p
    assert not np.any(rhs[0])
    if not clean: return
    cols=[]; h=[]
    for a,vs in zip(d,arr):
        by={tuple((int(np.sign(a))*(v[2]-vs[0][2])%p).tolist()) for v in vs}
        by.discard((0,)*t)
        if len(by)>1:
            print("unexpectedly more than two layer-2 signatures",flush=True)
            return
        if by:
            cols.append(next(iter(by)))
            h.append(abs(int(a)))
    phi2=int(totient(n-s-2))
    ans=exact_bounds(np.array(cols,dtype=np.int64).reshape(-1,t).T,rhs[2],h)
    print("j=2 phi/degree",phi2,comb(s,2)+1,"flexible",len(h),ans,flush=True)
    # Also test the unrestricted linear span: a rank jump here can
    # exclude all assignments independently of the bounds certificate.
    allcols=[(int(np.sign(a))*(v-vs[0]))%p
             for a,vs in zip(d,arr) for v in vs[1:]]
    A=np.stack(allcols+[rhs],axis=2)
    nv=A.shape[2]-1
    E=np.zeros((0,nv+1),dtype=np.int64)
    for j in range(K+1):
        r=n-s-j
        phi=int(totient(r))
        bound=comb(s,2)+comb(j,2)
        if r<=n//2 or phi<=bound:
            print("stopping degree induction",j,phi,bound,flush=True)
            break
        M,J=reduce(np.vstack((E,A[j])),nv)
        fail=bool(np.any(M[len(J):,-1]))
        print("j,phi,degree,rank,augmented rank",j,phi,bound,len(J),len(J)+int(fail),flush=True)
        if fail: break
        E=M[:len(J)]
    limb.cache_clear()

for s in (15,14,13):
    X,N=catalogue(s)
    for label,ss,text in trades:
        if s==ss: run(label,s,text,X,N)
```
