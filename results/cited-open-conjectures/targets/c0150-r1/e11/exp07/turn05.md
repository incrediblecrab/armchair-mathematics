```python
from collections import Counter
from functools import cache
from math import comb, prod
import networkx as nx
import numpy as np
from sympy import totient

# Entries are signed (one-based) indices, repeated by multiplicity below
# only after parsing the zero-based index:coefficient notation.
trades = {
 "12a": (12, "16:1 19:-1 32:-1 44:1 52:1 74:1 88:-1 95:1 149:-1 151:1 155:-1 164:-1 167:-1 169:1 211:-1 214:1 216:1 236:1 253:-1 255:1 290:1 294:-1 296:-2 308:-1 329:2 333:-1 393:1 412:1 416:-1 417:1 418:-1 448:-1 464:-1 468:-1 475:1 495:1 518:-1 545:1"),
 "12b": (12, "5:1 16:-1 73:-1 79:1 103:1 135:2 145:1 169:-1 173:-1 175:-1 177:-1 179:1 180:1 185:1 187:-1 220:-1 228:1 230:-1 239:1 254:-1 264:1 272:-1 281:1 285:-1 300:1 338:-1 356:1 387:-1 388:-1 392:1 393:1 421:1 433:-1 440:1 452:-1 463:-1 472:-1 481:-1 491:1"),
 "13": (13, "158:1 159:-1 211:1 218:1 246:-1 256:1 257:-1 259:-1 289:-1 297:1 307:1 309:1 383:-1 384:1 394:-1 399:1 424:1 431:1 461:-1 471:-1 472:1 474:1 482:1 511:-1 513:-1 516:-1 517:1 529:1 535:1 540:-1 541:-1 544:-1 545:2 556:-1 620:1 634:-1 636:1 638:-1 648:1 657:-1 662:-1 667:-1 669:-1"),
 "14": (14, "508:1 513:-2 530:1 541:1 544:-2 555:-1 565:-1 567:-2 568:1 578:-1 582:-2 598:1 601:1 603:1 609:-1 611:1 618:2 620:-1 679:-1 687:1 726:1 730:2 733:-1 738:-1 742:2 744:1 780:-1 836:-1 841:-1 863:1 865:-1 894:1 898:-1 901:1 963:-1 967:-1 968:1 979:1 982:-1 991:2 1002:1 1085:-2 1090:1 1097:-2 1101:1 1119:1 1149:1 1151:2 1159:1 1211:1 1240:-1 1247:-1 1248:2 1272:-1 1352:-1 1384:2 1437:-1 1443:-2 1545:1 1563:-1 1596:1 1624:-1 1746:-2 1836:-1 1838:1"),
 "15a": (15, "1813:1 1831:-1 1840:1 1864:-2 1881:2 2223:-1 2245:-2 2334:2 2521:-1 2656:1 2692:2 2780:3 2853:1 2862:-1 2873:-1 3016:3 3058:1 3156:1 3169:-1 3231:1 3235:-1 3286:-1 3631:-1 3705:1 3817:2 3896:-2 3928:-1 3984:-1 4133:1 4236:-1 4392:-1 4435:-1 4524:-1 4528:1 4606:2 4768:-2 4897:2 4969:-1 4990:-2 5045:1 5207:-1 5237:1 5321:1 5325:1 5361:-1 5470:-1 5832:1 6062:2 6314:1 6325:-3 6418:-1 6490:-1 6493:1 6496:1 6597:1 6690:-1 6817:-1 6938:-2 6982:-1 7097:1 7112:-1 7200:1 7346:-2 7401:1"),
 "15b": (15, "1797:1 1804:-1 1828:-1 1840:1 1845:1 1864:1 1885:-1 1899:1 1911:-1 1985:-1 2270:1 2283:-2 2286:-1 2325:-2 2334:2 2516:1 2692:-2 2780:-2 2792:-1 2830:1 2853:-1 2877:1 2987:1 2996:-1 3086:1 3121:1 3188:-1 3211:1 3348:-1 3391:1 3808:1 3845:-1 3942:1 4006:3 4058:2 4115:-1 4138:1 4235:1 4265:-1 4319:-2 4415:1 4519:2 4591:-1 4631:-1 4650:1 4823:-1 4847:-1 4886:1 4897:-2 4996:-1 5003:2 5013:-1 5088:1 5249:-2 5263:2 5321:1 5335:-1 5880:-1 5893:1 6119:-1 6231:-1 6402:1 6479:1 6597:1 6647:-1 6903:-2 6945:-1 7086:-1 7103:1 7168:1 7218:-1 7281:1 7459:1")
}

def rooted(G,v,parent):
    return tuple(sorted(rooted(G,w,v) for w in G[v] if w!=parent))

@cache
def opened(R):
    a={1:1}
    for C in R:
        b=Counter()
        for v,y in opened(C).items():
            j=v&15
            for u,x in a.items():
                b[u+v]+=x*y
                b[u+v-j+(1<<(4*j))]+=x*y
        a=b
    return a

@cache
def parts(n,lo=1):
    return ((),) if not n else tuple((j,)+t for j in range(lo,n+1) for t in parts(n-j,j))

@cache
def basis(s):
    D=[1]
    for j in range(1,s+1):
        D=[x-y for x,y in zip(D+[0]*j,[0]*j+D)]
    B={}
    for t in parts(s):
        a=D.copy()
        for j in t:
            for k in range(j,len(a)): a[k]+=a[k-j]
        g=s*(s-1)//2
        assert not any(a[g+1:])
        B[sum(1<<(4*j) for j in t)]=np.array(a[:g+1],dtype=object)*(-1)**(s-len(t))
    return B

def numerator(G):
    B=basis(len(G))
    return sum(c*B[k-(k&15)+(1<<(4*(k&15)))] for k,c in opened(rooted(G,0,-1)).items())

def rank(A,p):
    A=np.array(A%p,dtype=np.int64)
    r=0
    for j in range(A.shape[1]):
        t=np.flatnonzero(A[r:,j])
        if not len(t):continue
        i=r+int(t[0])
        A[[r,i]]=A[[i,r]]
        row=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*row)%p
        r+=1
    return r

P=998244353
def full_test(s,n,terms,options):
    q=3
    M=1<<(n-1).bit_length()
    omega=pow(3,(P-1)//M,P)
    z=np.array([pow(omega,i,P) for i in range(M)],dtype=np.int64)
    zi=z[(-np.arange(M))%M]
    power=[0]+[pow((1-pow(q,j,P))%P,-1,P) for j in range(1,n+1)]
    w=np.zeros(M,dtype=np.int64)
    for j in range(n,0,-1): w=(w*zi+power[j])%P
    D=prod_mod((1-pow(q,j,P) for j in range(1,n+1)),P)
    w=w*(D*pow(M,-1,P)%P)%P
    @cache
    def branch(R):
        B=[0,1]
        for C in R:
            S,A=branch(C)
            B=list(map(int,np.convolve(B,[S]+[-x for x in A[1:]])%P))
        return sum(x*power[j] for j,x in enumerate(B))%P,B
    @cache
    def factor(R):
        S,B=branch(R)
        v=np.zeros(M,dtype=np.int64)
        for x in reversed(B): v=(v*z+x)%P
        return (S-v)%P
    slots=[]
    for i,d in terms:
        for _ in range(abs(d)):
            slots.append([(factor((R,)),factor(R)) if d>0 else (factor(R),factor((R,)))
                          for R,e in options[i]])
    def value(c):
        a,b=w.copy(),w.copy()
        for k,idx in enumerate(c):
            x,y=slots[k][idx]
            a=a*x%P
            b=b*y%P
        return int(a.sum()%P),int(b.sum()%P)
    baseline=(0,)*len(slots)
    cases=[baseline]
    # One change per type, not one per identical copy.
    k=0
    for i,d in terms:
        for v in range(1,len(slots[k])):
            cases.append(baseline[:k]+(v,)+baseline[k+1:])
        k+=abs(d)
    rng=np.random.default_rng(s+n)
    for _ in range(512):
        cases.append(tuple(rng.integers([len(a) for a in slots])))
    delta=1
    ties=0
    for idx,c in enumerate(cases):
        a,b=value(c)
        if idx==0: first=(a,b)
        ties+=(a==b)
        delta=delta*(a-b)**2%P
    print("full N(3) mod",P,"baseline (+,-)",first,"tested",len(cases),
          "ties",ties,"product of squared differences",delta,flush=True)

def prod_mod(seq,p):
    a=1
    for x in seq:a=a*x%p
    return a

for label,(s,text) in trades.items():
    terms=[tuple(map(int,t.split(":"))) for t in text.split()]
    dct=dict(terms)
    assert sum(dct.values())==0
    m=sum(max(0,d) for _,d in terms)
    n=1+(2*s-1)*m
    options={}
    ns={}
    a={}
    b={}
    for i,G in enumerate(nx.nonisomorphic_trees(s)):
        if i not in dct:continue
        ns[i]=numerator(G)
        leaves=[v for v in G if G.degree(v)==1]
        a[i]=len(leaves)-1
        b[i]=sum(G.degree(next(iter(G[v])))==2 for v in leaves)
        options[i]=sorted({(rooted(G,next(iter(G[v])),v),int(G.degree(next(iter(G[v])))==2))
                           for v in leaves})
    assert not np.any(sum(d*ns[i] for i,d in terms))
    O1=sum(d*a[i]*ns[i] for i,d in terms)
    print("relation",label,"m",m,"n",n,"independent leaf assignments (labeled copies)",
          prod(len(options[i])**abs(d) for i,d in terms),flush=True)
    if np.any(O1):
        j=int(np.flatnonzero(O1)[0])
        print("all choices: k=s+1; first nonzero coefficient of sum d*a*N:",
              j,int(O1[j]),"degree",int(np.flatnonzero(O1)[-1]),
              "phi(n-k)",totient(n-s-1),flush=True)
    else:
        deg=s*(s-1)//2
        O2=np.zeros(deg+2,dtype=object)
        cols=[]
        for i,d in terms:
            es={e for R,e in options[i]}
            c=comb(a[i]+1,2)
            O2[:-1]+=d*c*ns[i]
            O2[1:]+=d*(c-2*(b[i]-min(es)))*ns[i]
            if len(es)>1:
                cols.append(np.r_[0,2*ns[i]])
        A=np.array(cols,dtype=object).reshape(-1,deg+2).T
        print("k=s+2 root-independent inconsistency test: flexible types, ranks mod 1000003,"
              " degree bound, phi(n-k):",len(cols),rank(A,1000003),
              rank(np.column_stack((A,O2)),1000003),deg+1,totient(n-s-2),flush=True)
    full_test(s,n,terms,options)
```
