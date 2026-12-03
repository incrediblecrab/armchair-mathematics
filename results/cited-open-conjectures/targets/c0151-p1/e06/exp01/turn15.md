```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations
from collections import Counter
from fractions import Fraction
import numpy as np
import networkx as nx

# Cover continuous two-level strata on EVERY remaining core, rather than
# choosing isolated ratios. For each nontrivial S take w_i=1 on S and
# w_i=x off S, 0<=x<=1. A fixed rational PSD Gram gives a quadratic
# margin on an interval; the exact 2x2 copositivity test is necessary and
# sufficient, including at the infinite-ratio endpoint x=0.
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
assert len(set(ten))==21 and len(set(eleven))==123
K, D = 90, 128

def run(name):
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    n = len(g)
    assert max(map(len,nx.find_cliques(g)))==3
    S = ((np.arange(1,(1<<n)-1)[:,None]>>np.arange(n))&1).astype(np.int64)
    ids = np.arange(len(S))
    def margin(Z):
        Y = Z@Z.swapaxes(-1,-2)
        assert np.max(abs(Y))<=4*K*K
        return 4*K**4-9*np.maximum(Y**2,(A*K*K+Y)**2)
    def fitted(b,x):
        d = np.sqrt(np.where(b,1.,max(x,1e-5)))
        lam,V = np.linalg.eigh(d[:,:,None]*A*d[:,None,:])
        X = V*np.sqrt(np.maximum(-lam,0))[:,None,:]/d[:,:,None]
        X /= np.maximum(1,np.linalg.norm(X,axis=2)/1.8)[:,:,None]
        return margin(np.rint(K*X).astype(np.int64))
    full = fitted(np.ones((1,n),dtype=int),1.)[0]
    def scalar(a,M,b):
        return np.einsum("bi,bij,bj->b",a,np.broadcast_to(M,(len(a),n,n)),b)
    def test(b,M,l,r):
        a,b1 = D*b+l*(1-b),D*b+r*(1-b)
        u,v,t = scalar(a,M,a),scalar(b1,M,b1),scalar(a,M,b1)
        good = (u>=0)&(v>=0)&(t>=0)
        for i in np.flatnonzero((u>=0)&(v>=0)&(t<0)):
            good[i] = int(u[i])*int(v[i])>=int(t[i])**2
        return good
    # Anchor only when the high cells induce a complete tripartite
    # graph. This is indispensable at a balanced tripartite endpoint:
    # rounding its exact null-space constraints would lose equality.
    anchor = {}
    simp = K*np.eye(3,dtype=np.int64)-K//3
    def anchored(idx):
        if idx in anchor:
            return anchor[idx]
        I = np.flatnonzero(S[idx])
        a = A[np.ix_(I,I)]
        _,c = np.unique(a,axis=0,return_inverse=True)
        if c.max()!=2 or not np.array_equal(a,c[:,None]!=c):
            anchor[idx] = []
        else:
            O = np.flatnonzero(1-S[idx])
            al = [np.flatnonzero([not A[i,I[c==j]].any() for j in range(3)]) for i in O]
            assert all(len(js) for js in al)
            Z = np.empty((n,3),dtype=np.int64)
            Z[I] = simp[c]
            out = []
            for mode in range(5):
                for i,js in zip(O,al):
                    f = np.array([A[i,I[c==j]].mean() for j in range(3)])
                    Z[i] = np.rint(simp[js].mean(axis=0) if mode==0 else
                                    simp[js[mode%len(js)]] if mode<=3 else -(f@simp))
                out.append(margin(Z))
            anchor[idx] = out
        return anchor[idx]

    stats = Counter()
    failed = []
    def visit(I,l,r):
        if not len(I):
            return
        stats["interval tests"] += len(I)
        for x in (None,(l+r)/(2*D),l/D,r/D):
            if not len(I):
                return
            b = S[I]
            M = full if x is None else fitted(b,x)
            ok = test(b,M,l,r)
            stats["spectral Gram intervals"] += int(ok.sum())
            I = I[~ok]
        if l==0 and len(I):
            keep = []
            for i in I:
                if any(test(S[i:i+1],M,l,r)[0] for M in anchored(int(i))):
                    stats["anchored intervals"] += 1
                else:
                    keep.append(i)
            I = np.asarray(keep,dtype=int)
        if not len(I):
            return
        if r-l==1:
            failed.extend((int(i),l,r) for i in I)
            return
        mid = (l+r)//2
        visit(I,l,mid)
        visit(I,mid,r)
    visit(ids,0,D)
    return A,S,stats,failed

def diagnose(name,A,b,l,r):
    w = 2*D*b+(l+r)*(1-b)
    d = np.sqrt(w/w.sum())
    lam,V = np.linalg.eigh(d[:,None]*A*d)
    def gram(sign):
        Z = np.rint(2000*V*np.sqrt(np.maximum(sign*lam,0))/d[:,None]).astype(np.int64)
        return (Z@Z.T).astype(object)
    W = np.outer(w,w).astype(object)
    H = gram(1)
    L,T = int((W*A*H).sum()),int((W*H**2).sum())
    N = int(w.sum())
    lower = Fraction(L**2,N*N*T) if L>0 else Fraction(0)
    upper = Fraction(int((W*(2000**2*A+gram(-1))**2).sum()),N*N*2000**4)
    print("first unresolved",name,"masses",w.tolist(),"exact s+/n²",
          str(lower),str(upper),flush=True)
    if lower>Fraction(4,9):
        print("CROSSING",name,"omega=3","Gram",H.tolist(),"L,H2",L,T,flush=True)

start = time.monotonic()
for names in (ten,eleven):
    total = Counter()
    missing = []
    first = True
    for name in names:
        if time.monotonic()-start>247:
            break
        A,S,st,fail = run(name)
        total.update(st)
        total["tested cores"] += 1
        total["tested rays"] += len(S)
        total["whole rays"] += len(S)-len({i for i,l,r in fail})
        total["all rays closed on core"] += not fail
        if fail:
            missing.append((name,len(fail)))
            if first:
                i,l,r = fail[0]
                diagnose(name,A,S[i],l,r)
                first = False
    print("order",len(A),"distinct high-cell sets (labels retained)",
          dict(total),"cores with uncovered intervals",missing,flush=True)
```
