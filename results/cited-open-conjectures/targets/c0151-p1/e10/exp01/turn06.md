```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, math, time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Batch the remaining lifts by saturated completion. A certificate using only
# common rows is also valid after adding every core-specific rewiring row:
# give those rows multiplier zero. No monotonicity of s+ is assumed.
ids = list(map(int, """2184904627632 4346439257856 4385001876236 4385010472608 4385023114113 4387267024468 6558396442272 6571249433008 6575523036033 7126317914032 7677177229088 7683544307360 8211434748817 8761731442096 8761731698432 8761731702272 8770271172256 8774532585120 8778793997984 8778802699936 8778810900416 8778810904320 8778811406400 8778812076800 8778844994560 8778845249536 8778845503488 8783055410848 8787333730048 8787334902528 8791595644992 8795621685312 10956301846840 13185314682944 14282728009504 15341454872320 15354339914496 15388632544000 15390778846976 15392390626048 16440932425216 16490290969152 16492186794056 17029310233472 17041120022304 17041120024224 17041120524384 17441643420320 17454243361537 17591932671648 17591949577984 17591950080064 17591950750464 17591983923200 17591984177152 19735357797120 19750397605296 20843458427456 20878771271572 21942970923904 21947248930816 21964428926976 23036054259120 24163452055552 24163452182528 24167629709824 24167755395840 25260823902984 25260836485512 27442550840992 27442616925344 27442651265696 27993484775180 27996605851296 27996668162816 28531366817536 28531442498304 28546449142496 28546449205984 28546486977968 28548496478720 28548563333632 28548563524096 28548622101248 28548622323456 28548630045184 28548630172160 28548630616576 28548630680064 29626583478016 31829834590080 35119720213248 35119728808448 35119787782912 35119916596096 35123499071489 35124040425472 35124106167296 35124182675456 35124190928896 35132714778624 35132731293696 35132764323840""".split()))
pairs = list(itertools.combinations_with_replacement(range(10), 2))
ix = np.array([i for i,j in pairs]); jx = np.array([j for i,j in pairs])
mult = 1 + (ix != jx).astype(np.int64)
def pack(M):
    return M[ix,jx] + (ix!=jx)*M[jx,ix]
def fastgram(A,w):
    s=np.sqrt(np.maximum(w,.0001))
    e,v=np.linalg.eigh(s[:,None]*A*s)
    return (v*np.sqrt(np.maximum(-e,0)))/s[:,None]
def test(gid):
    A=np.zeros((10,10),dtype=np.int64)
    for j in range(10):
        for i in range(j):
            A[i,j]=A[j,i]=(gid>>(j*(j-1)//2+i))&1
    # Coordinates are U_ij=w_i*w_j, i<=j, p.
    # All in [0,1]. All stored inequalities have INTEGER coefficients.
    rows=[]; rhs=[]
    def add(a,b=0,h=0):
        rows.append(np.r_[a,np.int64(h)]); rhs.append(int(b))
    add(mult,1);add(-mult,-1)
    E=np.eye(10,dtype=np.int64)
    for i in range(10):
        # d_i for the completion dominates the actual weighted degree.
        # Multiply each tangent lower bound on 1/(1-w_i) by each w_j.
        for k in (0,2,4,6):
            v=4*(256-32*k+256*E[i])-9*(16-k)**2*A[i]
            for j in range(10):add(pack(np.outer(v,E[j])))
        add(pack(9*(np.outer(E[i],A[i])-np.outer(np.ones(10,dtype=int),A[i]))),-4)
    gramlist=[]
    def gram(Z):
        D=40
        B=np.rint(D*Z).astype(np.int64)
        T=B@B.T
        H=T*T + A*np.maximum(0,D**4+2*D*D*T)
        add(-pack(H),0,D**4)
        gramlist.append(B)
    gram(fastgram(A,np.ones(10)/10))
    c=np.r_[np.zeros(55),-1.]
    for step in range(22):
        H=np.array(rows); b=np.array(rhs)
        # Exact rows are scaled only for numerical discovery.
        scale=np.maximum(1,np.max(np.abs(H),axis=1))
        r=linprog(c,A_ub=csr_matrix(H/scale[:,None]),b_ub=b/scale,
                  bounds=(0,1),method="highs")
        if not r.success:
            # Phase I with a box variable t relaxing all normalized rows.
            # An upper bound <0 on -t certifies infeasibility.
            Hp=np.column_stack([H,-scale]); c2=np.r_[np.zeros(56),1.]
            s=linprog(c2,A_ub=csr_matrix(Hp/scale[:,None]),b_ub=b/scale,
                      bounds=(0,1),method="highs")
            if not s.success:return ("unknown",step,None)
            obj=-c2.astype(np.int64); rr=s; HH=Hp; target=0
        else:
            obj=-c.astype(np.int64); rr=r; HH=H; target=4
        if not r.success or -r.fun<4/9-1e-8:
            # Exact box-residual verification, including both dual roundoff
            # and row scaling. Python integers avoid accumulator overflow.
            L=10**15
            dual=[max(0,int(round(-m*L/int(sc)))) for m,sc
                  in zip(rr.ineqlin.marginals,scale)]
            res=[int(v)*L for v in obj]; num=0
            for y,row,h in zip(dual,HH,rhs):
                if not y:continue
                num+=y*h
                for j in np.flatnonzero(row):res[j]-=y*int(row[j])
            num+=sum(max(0,v) for v in res)
            if 9*num<target*L:
                return ("empty" if target==0 else "bound",step,Fraction(num,L))
        if not r.success:return ("unknown",step,None)
        U=np.zeros((10,10))
        U[ix,jx]=U[jx,ix]=r.x[:55]
        w=U.sum(axis=1)
        gram(fastgram(A,w))
        # Rational separating directions for U>=0 in PSD order; also seed
        # optional-edge Gram certificates from conditional weight profiles.
        ev,vec=np.linalg.eigh(U)
        for e,v in zip(ev,vec.T):
            if e < -1e-7:
                z=np.rint(50*v/max(abs(v))).astype(np.int64)
                add(-pack(np.outer(z,z)))
        for j in np.argsort(-w)[:3]:
            if w[j]>1e-7:gram(fastgram(A,U[j]/w[j]))
    return ("open",step,round(-r.fun,8))
from collections import Counter
cnt=Counter(); unresolved=[]; worst=None
start=time.monotonic()
for gid in ids:
    typ,step,val=test(gid); cnt[typ]+=1
    if typ in ("open","unknown"):unresolved.append((gid,typ,val))
    if typ=="bound" and (worst is None or val>worst[0]):worst=(val,gid)
    if sum(cnt.values())<9 or sum(cnt.values())%20==0:
        print("progress",sum(cnt.values()),dict(cnt),gid,typ,step,str(val),flush=True)
    if time.monotonic()-start>242:break
print("processed",sum(cnt.values()),"of",len(ids),"counts",dict(cnt),
      "largest certified conditional bound",worst)
print("uncertified completion IDs and numerical status",unresolved)
```
