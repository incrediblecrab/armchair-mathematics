```python
import itertools, math
from fractions import Fraction
import numpy as np
import networkx as nx

# Strengthen the shell screen using the Fourier coefficients of the SAME
# graph invariant. A sign-valued degree-d function has integer spectrum
# after scaling by D=2^(d-1): expand (h+1)/2 in integral 0/1 monomials,
# then substitute y_e=(1-x_e)/2. Parseval gives total energy exactly D^2.
for v,d in [(6,7),(7,9)]:
    E=list(itertools.combinations(range(v),2))
    eid={e:i for i,e in enumerate(E)}
    m=len(E)
    C=[math.comb(m,k) for k in range(m+1)]
    D=1<<(d-1)
    budget=D*D
    P=np.array([[1<<eid[tuple(sorted((p[i],p[j])))] for i,j in E]
                for p in itertools.permutations(range(v))],dtype=np.int32)
    mult=[[] for _ in C]
    for g in nx.graph_atlas_g():
        if len(g)!=v: continue
        I=[eid[tuple(sorted(e))] for e in g.edges()]
        images=np.bitwise_or.reduce(P[:,I],axis=1,initial=0)
        mult[len(I)].append(len(np.unique(images)))
    assert list(map(sum,mult))==C
    allowed=[]
    valid=[]
    for k,W in enumerate(mult):
        a={0}
        for w in W: a.update([x+w for x in a])
        allowed.append(sorted(a))
        t=np.zeros(C[k]+1,dtype=bool); t[list(a)]=True
        valid.append(t)
    b=(d+1)//2
    nodes=list(range(b))+list(range(m-b+1,m+1))
    def entry(k,j):
        z=Fraction(C[k],C[j])*math.prod(Fraction(k-i,j-i) for i in nodes if i!=j)
        assert z.denominator==1
        return int(z)
    T=np.array([[entry(k,j) for j in nodes] for k in range(m+1)],dtype=np.int64)
    def half(J):
        return np.array(list(itertools.product(*[allowed[j] for j in J])),dtype=np.int64)
    U=half(nodes[:b])@T[:,:b].T
    V=half(nodes[b:])@T[:,b:].T
    k=m//2
    V=V[np.argsort(V[:,k])]
    lo=np.searchsorted(V[:,k],-U[:,k])
    hi=np.searchsorted(V[:,k],C[k]-U[:,k],side="right")
    rows=[]
    for i in range(len(U)):
        if U[i,0]!=0: continue  # normalize h(empty)=-1, then use absolute objective
        J=np.arange(lo[i],hi[i])
        for j in sorted(set(range(m+1))-set(nodes),key=lambda j:len(allowed[j])/C[j]):
            if not len(J): break
            t=U[i,j]+V[J,j]
            ok=(0<=t)&(t<=C[j])
            J=J[ok][valid[j][t[ok]]]
        if len(J): rows.extend(U[i]+V[J])
    rows=np.array(rows)
    def choose(n,r): return math.comb(n,r) if 0<=r<=n else 0
    K=np.array([[sum((-1)**i*choose(k,i)*choose(m-k,j-i) for i in range(j+1))
                 for j in range(d+1)] for k in range(m+1)],dtype=np.int64)
    raw=(2*rows-np.array(C))@K
    assert np.all(raw%((1<<m)//D)==0)
    Z=raw//((1<<m)//D)   # Z_j = sum_{|S|=j} D*hhat(S)
    score=np.abs(Z[:,0]+Z[:,1])
    cost=np.zeros(len(rows),dtype=np.int64)
    impossible=budget+1
    for j in range(d+1):
        # A Fourier coefficient is constant on its graph orbit. Minimize
        # sum_o size_o*a_o^2 subject to sum_o size_o*a_o=Z_j, a_o integer.
        W=mult[j]; g=math.gcd(*W); targets=Z[:,j]
        assert np.all(targets%g==0)
        if len(W)==1:
            cost+=W[0]*(targets//W[0])**2
            continue
        cap=budget//g
        # |sum w*a| <= sum w*a^2: clipping at +/-cap cannot discard any
        # partial assignment of energy at most cap, even with cancellation.
        dp=np.full(2*cap+1,cap+1,dtype=np.int32)
        dp[cap]=0
        for w0 in W:
            w=w0//g
            nd=dp.copy()
            for a in range(1,math.isqrt(cap//w)+1):
                shift=w*a; add=w*a*a
                np.minimum(nd[shift:],dp[:-shift]+add,out=nd[shift:])
                np.minimum(nd[:-shift],dp[shift:]+add,out=nd[:-shift])
            dp=nd
        x=targets//g
        ok=np.abs(x)<=cap
        add=np.full(len(x),impossible,dtype=np.int64)
        add[ok]=g*dp[cap+x[ok]]
        cost+=add
    print("vertices, degree, normalized profiles:",v,d,len(rows))
    for label,ok in [("shell",np.ones(len(rows),dtype=bool)),
                     ("aggregate spectral l1",np.abs(Z).sum(axis=1)<=budget),
                     ("orbit integer energy",cost<=budget)]:
        print(label,"survivors",int(ok.sum()),"above 1",int(np.sum(ok&(score>D))),
              "exact upper bound",Fraction(int(score[ok].max()),D))
    best=np.max(score[cost<=budget])
    cand=np.flatnonzero((cost<=budget)&(score==best))
    print("number of leading profiles:",len(cand),"first profile, layer sums, energy lower bound:",
          rows[cand[0]].tolist(),Z[cand[0]].tolist(),int(cost[cand[0]]),flush=True)
```
