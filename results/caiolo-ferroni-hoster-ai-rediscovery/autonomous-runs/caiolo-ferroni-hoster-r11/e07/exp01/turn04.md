```python
from itertools import accumulate
from math import comb
from time import monotonic

A,B,C,D = 3,12,48,192
CH = {A|B,A|C,A|D,B|C,B|D}
seps = {7:[(1,7),(1,1)], 9:[(1,32),(1,4),(1,1)],
        11:[(1,64),(1,10),(1,2),(1,1)],
        13:[(1,256),(1,32),(1,6),(1,2),(1,1)]}

def rank(n,S):
    j=S.bit_count()
    if n==8:
        return 3 if S in CH else min(4,j)
    if j!=3:
        return min(3,j)
    a,b,c=(i+1 for i in range(7) if S>>i&1)
    return 2 if a^b^c==0 else 3

def extras(n,t):
    if n==1:
        yield (t,)
    else:
        for i in range(t+1):
            for tail in extras(n-1,t-i):
                yield (i,)+tail

def geometry(n):
    E=(1<<n)-1
    F=sorted((f for f in range(E+1) if all(
        rank(n,f|1<<i)>rank(n,f) for i in range(n) if not f>>i&1)),
        key=lambda f:(rank(n,f),f))
    I=range(len(F))
    q=[rank(n,f) for f in F]
    low=[[i for i in I if F[i]&g==F[i]] for g in F]
    up=[[i for i in I if F[i]&g==g] for g in F]
    mu=[]
    for f in I:
        row={f:1}
        for g in low[f][:-1]:
            for t,v in mu[g].items():
                row[t]=row.get(t,0)-v
        mu.append(row)
    members=[tuple(i for i in range(n) if f>>i&1) for f in F]
    return F,q,up,mu,members

def certificate(n,r):
    F,q,up,mu,members=geometry(n)
    I=range(len(F)); top=I[-1]; s=q[-1]; k=r-s; d=(r-1)//2
    ell=[k+i for i in q]
    atoms=[F.index(1<<i) for i in range(n)]
    tot=max(n,r)
    anchors=[[sum(1+t[i] for i in inds) for inds in members]
             for t in extras(n,tot-n)]
    assert len(anchors)==comb(tot-1,n-1)
    positive=[]; difmins=[]; rescued=[]
    # Homogeneous specialization: replace (1+x) by u and x by v in
    # every symmetric polynomial's gamma expansion. No packed integers.
    tests=[("constant",1,0,1,1)]
    for i,(a,b) in enumerate(seps[r],1):
        tests.append(((a,b),b,-a*b,(-1)**i,b**d))
    tests.append(("leading",0,1,1,1))
    for label,u,v,sign,scale in tests:
        S=[1,u]
        for j in range(2,r+1):
            S.append(u*S[-1]-v*S[-2])
        K=[(-1)**j*t for j,t in enumerate(S)]
        # For a positive gap g, (-x)^g-K_g = (-1)^(g+1) S_(g-1).
        BK=[None]+[(-1)**(g+1)*S[g-1] for g in range(1,r+1)]
        vb=[1]
        for j in range(1,r):
            vb.append(-sum(comb(j,t)*vb[t]*K[j-t] for t in range(j)))
        h=[None]*len(F)
        for f in reversed(range(top)):
            h[f]=BK[s-q[f]]-sum(K[q[g]-q[f]]*h[g] for g in up[f][1:-1])
        W=[[0]*r for f in I]
        R=[[] for f in I]
        for f in I:
            for j in range(ell[f]):
                weight=vb[j]*(BK[r-j]-sum(K[ell[g]-j]*h[g] for g in up[f][:-1]))
                for t,z in mu[f].items():
                    W[t][j]+=z*weight
            if f!=top:
                R[f]=[h[f]*sum(comb(N,j)*vb[j]*K[ell[f]-j] for j in range(N+1))
                      for N in range(ell[f])]
        def scaled(t):
            assert t%scale==0
            return sign*t//scale
        W=[[scaled(t) for t in row] for row in W]
        R=[[scaled(t) for t in row] for row in R]

        # D[f][N][j] is the j-th univariate forward difference of the
        # polynomial part for f, and C bounds the finite-support correction.
        DD=[]; CC=[]
        for f in I:
            DD.append([tuple(sum(W[f][l]*comb(N,l-j) for l in range(j,r))
                             for j in range(r)) for N in range(tot+1)])
            tab=[]
            for N in range(tot+1):
                if N>=len(R[f]):
                    tab.append((0,0,0))
                else:
                    t=R[f][N]; tail=R[f][N+1:]+[0]
                    L=min([t]+tail) if F[f] else t
                    slope=min([0]+[(x-t)//i for i,x in enumerate(tail,1)])
                    tab.append((t,L,slope))
            CC.append(tab)

        boundmin=diffmin=None; rescue=0; failed=False
        for ns in anchors:
            der=[DD[f][N] for f,N in enumerate(ns)]
            # Every mixed difference has support spanning a base flat f.
            # Its order j is >= rank(f), and the containing flats are up[f].
            lo=min(sum(der[g][j] for g in up[f]) for f in range(1,top+1)
                   for j in range(q[f],r))
            diffmin=lo if diffmin is None else min(diffmin,lo)
            p0=sum(row[0] for row in der)
            c0=lb=p0
            slopes=[sum(der[g][1] for g in up[i]) for i in atoms]
            for f,N in enumerate(ns):
                t,L,beta=CC[f][N]
                c0+=t; lb+=L
                for i in members[f]:
                    slopes[i]+=beta
            rescue+=lb<=0
            bound=max(lb,c0) if min(slopes)>=0 else lb
            boundmin=bound if boundmin is None else min(boundmin,bound)
            if lo<0 or bound<=0:
                print("BOUND INCONCLUSIVE",n,r,label,"anchor masses",ns,
                      "mixed minimum",lo,"constant/absolute/linear",c0,lb,min(slopes),
                      flush=True)
                failed=True
                break
        if failed and label not in ("constant","leading"):
            raise AssertionError("interior certificate failed")
        positive.append(boundmin); difmins.append(diffmin); rescued.append(rescue)
    print("base/rank",n,r,"labeled anchors",len(anchors),
          "signed lower bounds [constant, separators, leading]",positive,
          "minimum higher differences",difmins,"linear rescues",rescued,flush=True)

# Separate check from Defs. 2.4, 2.8 and 3.1: no base-flat formula, VK,
# homogeneous specialization, or packed polynomials in this calculation.
def direct(n,m,k):
    copies=[1<<i for i,t in enumerate(m) for _ in range(t)]
    E=(1<<len(copies))-1
    support=[0]*(E+1)
    ranks=[0]*(E+1)
    for S in range(1,E+1):
        b=S&-S
        support[S]=support[S^b]|copies[b.bit_length()-1]
        ranks[S]=min(S.bit_count(),k+rank(n,support[S]))
    L=[S for S in range(E+1) if all(ranks[S|1<<i]>ranks[S]
         for i in range(len(copies)) if not S>>i&1)]
    r=ranks[E]
    assert L[0]==0 and L[-1]==E
    h={E:(1,)}; pairs=0
    for f in reversed(L[:-1]):
        sup=[g for g in L if g&f==f]
        assert sup[0]==f
        # Zeta accumulation over strict supersets, simultaneously computing
        # mu(f,g) and the coefficients of chi^rev(f,g)=sum mu(f,w)x^rk(f,w).
        mu={f:1}
        acc={g:[0]*(ranks[g]-ranks[f]+1) for g in sup}
        H=[0]*(r-ranks[f])
        for i,g in enumerate(sup):
            p=acc[g]; d=len(p)-1
            if d:
                mu[g]=-sum(p)
            p[d]=mu[g]
            for t in sup[i+1:]:
                if g&t==g:
                    acc[t][d]+=mu[g]
            if d:
                assert sum(p)==0
                sg=(-1)**d
                reduced=[-sg*t for t in accumulate(p[:-1])]
                for a,c in enumerate(reduced):
                    for b,e in enumerate(h[g]):
                        H[a+b]+=c*e
        pairs+=len(sup)-1
        h[f]=tuple(H)
    p=h[0]; g=[]
    for j in range((r+1)//2):
        g.append(p[j]-sum(c*comb(r-1-2*i,j-i) for i,c in enumerate(g)))
    assert p==p[::-1]
    cert=[sum(c*(-a)**i*b**((r-1)//2-i) for i,c in enumerate(g)) for a,b in seps[r]]
    print("defining convolution",n,m,"k",k,"flats/pairs",len(L),pairs,
          "H ascending",p,"Gamma ascending",g,"cleared interior signs",cert,flush=True)

start=monotonic()
for r in (7,9,11,13):
    for n in (7,8):
        certificate(n,r)
direct(7,(3,2,2,1,1,1,1),4)
direct(8,(2,1,3,1,1,1,1,1),3)
print("elapsed",round(monotonic()-start,1))
```
