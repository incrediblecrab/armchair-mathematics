```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from functools import lru_cache
from itertools import combinations
from collections import Counter
from fractions import Fraction
import numpy as np
import networkx as nx

# Extend the exact two-level result to continuous THREE-level weights.
# For high set H strictly inside T=high+middle, the cone has three rays:
# 1_H, 1_T, 1_all. Thus each local Gram requires only an exact 3x3
# copositivity test. Splits are on the two-dimensional projective simplex,
# not in the ambient 9- or 10-dimensional simplex.
ten = r"""I?LTMRo~w I?LT]^u}W I@R|uvi{W I@T|]ni{W I@UR|zeyW
I@U^F^u}_ I@UmfF|~_ I@UmfNx~_ I@UmfVt~_ I@UmfZr~_ I@Um~Zr~?
I@VdUf|~_ I@VfVe}vO I@Y]nfl}_ IB]leZRx_ IFHL]Zu}O IGL\mrrzo
IHUuS~k{_ IIe`}nj~? IKLT]Zr~? IKNJlnYyW""".split()
eleven = r"""J?Ca\fSyF~_ J?Dl]np}nx? J?DlnRqvvz? J?DlnRrvvx? J?DlnVsvfr?
J?Dlnbivvz? J?Dlnfkvfr? J?DnVa{t~}? J?H\mroz~v? J?H\mrwx~u?
J?LTMRp~n}? J?LTMRr~N}? J?LTMT~|fq_ J?LTMVo~^|? J?LTM^u}^{?
J?LTNbJ~N}? J?LTNbM}^}? J?LTNrivNm? J?LT]^{|fq_ J?LTmvey^w?
J?LTnRfvVs? J?LTnRrvV[? J?LU^Jsnvv? J?LVdZL|vt? J?LVfJhnu|?
J?LZ[ul{vh_ J?LZtNN}Ni_ J?L\mrey^e? J?L\mrkzvf? J?L\mrt}n]?
J?L]\noz^t? J?NIdFr~N}? J?NMb^ol~|? J?NMbnoj~|? J?St^Jov~v?
J?St^Jpvvt? J?Uh}ni{^w_ J?Ujlvor~x? J?Ujlvoz]|? J@Ci\fVyvx_
J@DLNRX|n}? J@DLNRY|^}? J@Dc^RY|^}? J@Dk}riz^m? J@HKmrwx~}?
J@L\]rh|nm? J@L\]rqz^m? J@L\^bZzVk? J@L]mqnzFe_ J@OZCMgsF~_
J@OZLvZzVh_ J@O\]jf~Nu? J@O|ujduvT? J@P\^RYn^m? J@QJlrov~^?
J@Q\Q~i{vh? J@Q\R^Y|^{? J@Q^DPZ|^}? J@Q^DVT]^{? J@Qgufa~^|?
J@Qmcpf}^}? J@Qmcpxx~}? J@RP|^YyVh_ J@RTSpj|^}? J@S\]jcx~v?
J@Sl]jct~v? J@Tc^E]^vj? J@Tc|^UyV`_ J@Td]jcf~v? J@TdlrNufI_
J@Td|zTynw? J@TjlVSf~r? J@TjlVSn]v? J@Tt\vovnZ? J@UBZmmtVp_
J@UL]jc\~v? J@UR|zey^w? J@U\]hf}Nu? J@Ua|^UyV`_ J@Ud]jcV~v?
J@UjlzUyvp? J@Uj|zUyV`_ J@UmnVt}fw? J@VdUd~~V{? J@YYnFYj~y?
J@YYvFunvy? JACnNQ{{}}? JAKlmZct~v? JAK}]izxVs_ JA_|bVhvvl?
JAdlju{zVd_ JAf`PfB~^|? JBHK|NL}ny? JBHK|Zku~m? JBI]P~gvnN?
JBI]TNhV~{? JBI]TNh^u|? JBLs~Rkrvf? JBW{~JL{nu? JBY^LvivVh?
JBjC`\N|vt? JGD\Tjpun]? JGLS^a~vv{? JGL\milunu? JGMMlz[^ff?
JG`\`rXx~}? JGcytnUzfr? JHS\]jl|fu? JHU\Unm|fq? JHU^LvYzVh?
JIe_hVB~^|? JK?yt^M}^{? JK?y|zYyvX? JK?}Qqj|^}? JK?}Q}m}^{?
JK?}]vi^Tx? JKUm@kzvv\? JLCi|ZKt~V? J`LZ[ul{ni? J`LZ[ul{vh?
J`L[rUtznm? J`UjSlvmvw? Ja`ljt{mly?""".split()
assert len(set(ten)) == 21 and len(set(eleven)) == 123
K = 90

@lru_cache(None)
def flags(n):
    full = (1<<n)-1
    V = ((np.arange(full+1)[:,None]>>np.arange(n))&1).astype(np.int64)
    h,t = [],[]
    for b in range(1,full):
        a = (b-1)&b
        while a:
            h.append(a)
            t.append(b)
            a = (a-1)&b
    assert len(h) == 3**n-3*2**n+3
    return V,np.array(h),np.array(t)

def copos(a,b,c,p,q,r):
    # Diagonals a,b,c; off-diagonals p=12,q=13,r=23. If at least
    # two adverse pairs meet at one vertex, minimize over that variable.
    # Its unconstrained minimizer is nonnegative, leaving a 2x2 test.
    ok = (a>=0)&(b>=0)&(c>=0)
    ok &= ((p>=0)|(p*p<=a*b)) & ((q>=0)|(q*q<=a*c)) & ((r>=0)|(r*r<=b*c))
    z = ok & (((p<0)&(q<0))|((p<0)&(r<0))|((q<0)&(r<0)))
    if np.any(z):
        A,B,C,P,Q,R = (v[z] for v in (a,b,c,p,q,r))
        det = A*B*C+2*P*Q*R-A*R*R-B*Q*Q-C*P*P
        ok[z] = ((det>=0) |
                 (((P>=0)|(Q>=0)|(A*R>=P*Q)) &
                  ((P>=0)|(R>=0)|(B*Q>=P*R)) &
                  ((Q>=0)|(R>=0)|(C*P>=Q*R))))
    return ok

def test(a,b,c,p,q,r):
    vals = [np.asarray(v) for v in (a,b,c,p,q,r)]
    if not len(vals[0]):
        return np.zeros(0,dtype=bool)
    # |det| <= 6 max|entry|^3; exact Python ints for larger minors.
    if max(int(abs(v).max()) for v in vals)>1000000:
        vals = [v.astype(object) for v in vals]
    return np.asarray(copos(*vals),dtype=bool)

def fitted(A,w):
    d = np.sqrt(np.maximum(w,.00001))
    lam,U = np.linalg.eigh(d[...,None]*A*d[...,None,:])
    X = U*np.sqrt(np.maximum(-lam,0))[...,None,:]/d[...,None]
    X /= np.maximum(1,np.linalg.norm(X,axis=-1)/1.8)[...,None]
    Z = np.rint(K*X).astype(np.int64)
    return margin(A,Z)

def margin(A,Z):
    H = Z@Z.swapaxes(-1,-2)
    assert np.max(abs(H))<=4*K*K
    return (144*(4*K**4-9*np.maximum(H**2,(A*K*K+H)**2)))//K**4

def proper_sets(A):
    n = len(A)
    full = (1<<n)-1
    adj = [sum(1<<int(i) for i in np.flatnonzero(row)) for row in A]
    ind = [True]+[False]*full
    for s in range(1,full+1):
        bit = s&-s
        ind[s] = ind[s^bit] and not (s&adj[bit.bit_length()-1])
    indep = [s for s in range(full+1) if ind[s]]
    maximal = [s for s in indep if not any(ind[s|b] for b in
               (1<<i for i in range(n) if not (s>>i&1)))]
    # Every maximal induced 3-colorable set is a union of three
    # independent sets, each extendible to a maximal independent set.
    good = {a|b|c for a in maximal for b in maximal for c in maximal}
    assert full not in good
    return sorted((s for s in good if not any(s!=t and s&t==s for t in good)),
                  key=lambda s:-s.bit_count())

def run(name,deadline):
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    n = len(A)
    V,HH,TT = flags(n)
    full = len(V)-1
    h,t = HH,TT
    counts = Counter()
    cols = proper_sets(A)
    def screen(M):
        nonlocal h,t
        # Polarization avoids materializing a matrix of all subset pairs.
        d = np.sum((V@M)*V,axis=1)
        a,b = d[h],d[t]
        c = np.full(len(h),d[-1])
        ok = test(2*a,2*b,2*c,a+b-d[t^h],a+c-d[full^h],b+c-d[full^t])
        h,t = h[~ok],t[~ok]
        return int(ok.sum())

    counts["global spectral"] += screen(fitted(A,np.ones(n)))
    for s in cols:
        if not len(h):
            break
        C = A*V[s,:,None]*V[s,None,:]
        # Pinch the negative spectral witness to this 3-colorable
        # induced subgraph. Coefficients on ALL edges are <=0, so this
        # auxiliary bound, like the robust Grams, survives deletions.
        counts["3-color pinching"] += screen(4-9*A+3*C)
    # Inductive determinant on proper bipartitions. Use ONLY partitions
    # whose two blocks have at most nine cells (already proved); the
    # sum of squared positive eigenvalues of the comparison matrix
    # is bounded by Q² if (Q-a)(Q-b)>=e_cross and a+b<=Q.
    if len(h):
        om = [0]*len(V)
        nb = [sum(1<<int(i) for i in np.flatnonzero(r)) for r in A]
        for s in range(1,full+1):
            b = s&-s
            om[s] = max(om[s^b],1+om[s&nb[b.bit_length()-1]])
        assert om[-1]==3
        cuts = [s for s in range(1,1<<(n-1))
                if max(s.bit_count(),n-s.bit_count())<=9
                and min(om[s],om[full^s])<=2]
        cuts.sort(key=lambda s:(om[s]+om[full^s],abs(n-2*s.bit_count())))
        for s in cuts:
            if not len(h) or time.monotonic()>=deadline:
                break
            v = V[s]
            a = 4-(6-6//om[s])*v
            b = 4-(6-6//om[full^s])*(1-v)
            M = np.outer(a,b)+np.outer(b,a)-36*A*(v[:,None]!=v)
            counts["PSD block compression"] += screen(M)

    if not len(h):
        return counts,len(HH),0,None

    @lru_cache(None)
    def anchor(s,mode):
        I = np.flatnonzero(V[s])
        B = A[np.ix_(I,I)]
        _,c = np.unique(B,axis=0,return_inverse=True)
        if c.max()!=2 or not np.array_equal(B,c[:,None]!=c):
            return fitted(A,np.where(V[s],1.,.025 if mode==0 else .18))
        simp = K*np.eye(3,dtype=np.int64)-K//3
        Z = np.empty((n,3),dtype=np.int64)
        Z[I] = simp[c]
        for i in np.flatnonzero(1-V[s]):
            f = np.array([A[i,I[c==j]].mean() for j in range(3)])
            free = np.flatnonzero(f==0)
            assert len(free)
            Z[i] = np.rint(simp[free].mean(axis=0) if mode==0 else -(f@simp))
        return margin(A,Z)

    def verify(R,M):
        C = R@M@R.swapaxes(1,2)
        return test(C[:,0,0],C[:,1,1],C[:,2,2],C[:,0,1],C[:,0,2],C[:,1,2])

    def local(ids,R,depth):
        for k in range(7):
            if not len(ids):
                break
            if k in (0,5,6):
                w = R.sum(axis=1) if k==0 else (3*R[:,k-5]+R.sum(axis=1))
                M = fitted(A,w/w.max(axis=1)[:,None])
            else:
                masks = h[ids] if k%2 else t[ids]
                M = np.array([anchor(int(s),(k-1)//2) for s in masks])
            ok = verify(R,M)
            counts["local Gram leaves"] += int(ok.sum())
            ids,R = ids[~ok],R[~ok]
        if not len(ids) or depth>=5 or time.monotonic()>=deadline:
            return set(map(int,ids))
        x,y,z = R[:,0],R[:,1],R[:,2]
        xy,yz,zx = x+y,y+z,z+x
        failed = set()
        for rays in ((x,xy,zx),(xy,y,yz),(zx,yz,z),(xy,yz,zx)):
            failed.update(local(ids,np.stack(rays,axis=1),depth+1))
        return failed

    pending = set()
    for off in range(0,len(h),96):
        if time.monotonic()>=deadline:
            pending.update(range(off,len(h)))
            break
        ids = np.arange(off,min(len(h),off+96))
        R = np.stack((V[h[ids]],V[t[ids]],np.ones((len(ids),n),dtype=np.int64)),axis=1)
        pending.update(local(ids,R,0))
    counts["whole flags by local Grams"] += len(h)-len(pending)
    first = None
    if pending:
        k = min(pending)
        first = (name,int(h[k]),int(t[k]))
    return counts,len(HH)-len(pending),len(pending),first

def point_certificate(first):
    name,h,t = first
    A = nx.to_numpy_array(nx.from_graph6_bytes(name.encode()),dtype=np.int64)
    V,_,_ = flags(len(A))
    w = 17*V[h]+5*V[t]+1
    N = int(w.sum())
    s = np.sqrt(w/N)
    lam,U = np.linalg.eigh(s[:,None]*A*s)
    def gram(sign):
        Z = np.rint(2000*U*np.sqrt(np.maximum(sign*lam,0))/s[:,None]).astype(np.int64)
        return (Z@Z.T).astype(object)
    W = np.outer(w,w).astype(object)
    H = gram(1)
    L,T = int((W*A*H).sum()),int((W*H**2).sum())
    lo = Fraction(L**2,N*N*T) if L>0 else Fraction(0)
    up = Fraction(int((W*(4000000*A+gram(-1))**2).sum()),N*N*4000000**2)
    print("first open flag interior",name,"weights",w.tolist(),"exact s+/n²",lo,up,flush=True)
    if lo>Fraction(4,9):
        print("CROSSING",name,"omega",max(map(len,nx.find_cliques(nx.from_numpy_array(A)))),
              "integer Gram",H.tolist(),"L,H2",L,T,flush=True)

start = time.monotonic()
for n,names,stop in ((10,ten,start+108),(11,eleven,start+260)):
    stats = Counter()
    misses = []
    first = None
    for k,name in enumerate(names):
        now = time.monotonic()
        if now>=stop:
            break
        # Allocate time fairly while allowing easy cores to return unused time.
        deadline = now+(stop-now)/(len(names)-k)
        st,closed,miss,example = run(name,deadline)
        stats.update(st)
        stats["cores"] += 1
        stats["complete cores"] += not miss
        stats["whole flags"] += closed
        stats["open flags"] += miss
        if miss:
            misses.append((name,miss))
            if first is None:
                first = example
    print("order",n,dict(stats),"first incomplete cores",misses[:8],flush=True)
    if first:
        point_certificate(first)

# Reproducible near-equality control with an exact, small certificate,
# independent of the fitting and of any root isolation.
name = ten[1]
A = nx.to_numpy_array(nx.from_graph6_bytes(name.encode()),dtype=np.int64)
V,_,_ = flags(len(A))
p = 10**6
for T in combinations(range(len(A)),3):
    if not all(A[i,j] for i,j in combinations(T,2)):
        continue
    w = np.ones(len(A),dtype=np.int64)
    w[list(T)] = p
    N,P = int(w.sum()),int(w@A@w)
    best = max((int((w*V[s])@A@(w*V[s])),s) for s in proper_sets(A))
    PH,s = best
    if 4*N*N-9*P+3*PH>0:
        print("strict near-equality control",name,"triangle",T,"weights",w.tolist(),
              "n,2m",N,P,"3-color retained cells",np.flatnonzero(V[s]).tolist(),
              "2m(retained)",PH,"exact 9*Delta >=",4*N*N-9*P+3*PH,
              "exact R >=",Fraction(9*p*p,N*N),flush=True)
        break
```
