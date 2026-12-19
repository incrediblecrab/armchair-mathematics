```python
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
from itertools import combinations, permutations
from collections import defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix

# Order-two relaxation on ALL pairs of flat heights. Condition every
# interval witness on a single height, not just on incident heights.
# Also use the fact that the full indicator moment matrix must be PSD.
# An eigenvector supplies only a proposed cut: its coefficients are
# rounded to integers and the entire square is expanded exactly.
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
p=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quads={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quads|{sum(t) for t in combinations(p,3) if not any(sub(sum(t),h) for h in quads)})
F=L+H
LH={i:[h for h in H if sub(i,h)] for i in L}
HL={h:[i for i in L if sub(i,h)] for h in H}
def image(s,f):return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[{s:image(s,f) for s in p+F} for f in permutations(range(8)) if {image(s,f) for s in quads}==quads]
def C2(t):return t*(t-1)//2
def C3(t):return t*(t-1)*(t-2)//6
def name(s):return ''.join(str(i+1) for i in range(8) if s>>i&1)
def reps(S,G):
    seen=set()
    for s in S:
        if s not in seen:
            seen.update(f[s] for f in G)
            yield s

def run(linecap,fix,end):
    m=6
    G=[f for f in aut if {f[s]:t for s,t in fix.items()}==fix]
    D={s:tuple([fix[s]]) if s in fix else tuple(range(1+(linecap if s in LH else m))) for s in F}
    ub=[]; key={}; R=[];C=[];V=[];rhs=[];eq=[];dup=set()
    def var(top=1):
        ub.append(top)
        return len(ub)-1
    # -1 is the constant and -2 is an identically zero moment.
    occ={s:min(f[s] for f in G) for s in F}
    cp={(s,h):min((f[s],f[h]) for f in G) for s in F for h in F if s!=h}
    def single(s,b):
        if len(D[s])==1:return -1
        k=(occ[s],b)
        if k not in key:key[k]=var()
        return key[k]
    def pair(s,b,h,c):
        if s==h:return single(s,b) if b==c else -2
        if len(D[s])==1:return single(h,c)
        if len(D[h])==1:return single(s,b)
        k=min((*cp[s,h],b,c),(*cp[h,s],c,b))
        if k not in key:key[k]=var()
        return key[k]
    def add(terms,cap=0,e=False,force=False):
        z=defaultdict(int)
        for j,w in terms:
            if j!=-2 and w:z[j]+=int(w)
        cap-=z.pop(-1,0);z={j:w for j,w in z.items() if w}
        if not force:
            if not z and (cap==0 or (not e and cap>=0)):return
            if not e and cap>=sum(max(0,w)*ub[j] for j,w in z.items()):return
            code=(e,cap,tuple(sorted(z.items())))
            if code in dup:return
            dup.add(code)
        r=len(rhs);rhs.append(cap);eq.append(e)
        for j,w in z.items():R.append(r);C.append(j);V.append(w)
    singlecols={(s,b):single(s,b) for s in F for b in D[s]}
    for s in reps(F,G):
        add([(single(s,b),1) for b in D[s]],1,True)
        stab=[f for f in G if f[s]==s]
        for h in reps([x for x in F if x!=s],stab):
            for b in D[s]:
                add([(pair(s,b,h,c),1) for c in D[h]]+[(single(s,b),-1)],e=True)
    # Rows for all short intervals. The remaining witnesses are those
    # on [0,E] and [q,E], with q a point; put these in explicitly.
    short=[]
    for h in H:
        for q in p:
            if h&q:short.append(([(i,1) for i in HL[h] if i&q]+[(h,-1)],0))
        for i,j in combinations(HL[h],2):
            if not i&j:short.append(([(i,1),(j,1),(h,-1)],0))
    for i in L:short.append(([(h,1) for h in LH[i]]+[(i,1-len(LH[i]))],13))
    for s in reps(F,G):
        stab=[f for f in G if f[s]==s]
        for b in D[s]:
            v=single(s,b)
            Z={h:[(pair(s,b,h,c),c) for c in D[h] if c] for h in F}
            for row,cap in short:
                add([(j,c*w) for h,w in row for j,c in Z[h]]+[(v,-cap)])
            for q in [0]+list(reps(p,stab)):
                stab2=[f for f in stab if not q or f[q]==q]
                out=[t for t in p if t!=q]
                ys={t:var(13) for t in reps(out,stab2)}
                y={t:ys[next(a for a in ys if any(f[t]==a for f in stab2))] for t in out}
                add([(j,1) for j in y.values()]+[(v,-13)],e=True)
                for h in reps([h for h in F if sub(q,h)],stab2):
                    add(Z[h]+[(j,-1) for t,j in y.items() if t&h])
    # Expanded point-square and its comparison with 3Q-2-sum(t).
    # If Q^2=sum(t^2), the RHS comparison need not hold; retain only
    # the always valid square here.
    for q in reps(p,G):
        z=[]
        for h in H:
            if h&q:z += [(single(h,c),c*c) for c in D[h]]
        for i in L:
            if i&q:
                z += [(single(i,b),26*b+(len(LH[i])-1)*b*b) for b in D[i]]
                z += [(pair(i,b,h,c),-2*b*c) for h in LH[i] for b in D[i] for c in D[h]]
        add(z,169)
    loss=[];vloss=[]
    for h in H:
        loss += [(single(h,c),C3(c)) for c in D[h]]
        vloss += [(single(h,c),c**3) for c in D[h]]
    for i in L:
        k=len(LH[i])-1
        for b in D[i]:
            loss.append((single(i,b),(12+k*b)*C2(b)-k*C3(b)))
            vloss.append((single(i,b),39*b*b+2*k*b**3))
            for h in LH[i]:
                for c in D[h]:
                    loss.append((pair(i,b,h,c),-C2(b)*c))
                    vloss.append((pair(i,b,h,c),-3*b*b*c))
    target=len(rhs)
    add([(j,-w) for j,w in loss],-221,force=True)
    add(vloss,2196,force=True)

    # Eliminate one indicator per flat in the PSD matrix, retaining the
    # constant. Precompute its packed lower triangle for exact square cuts.
    inds=[None]+[(s,b) for s in F for b in D[s][1:]]
    ii,jj=np.tril_indices(len(inds))
    def entry(a,b):
        if a is None:return -1
        if b is None:return single(*a)
        return pair(*a,*b)
    ids=np.array([entry(inds[a],inds[b]) for a,b in zip(ii,jj)])
    n=len(ub);upper=np.array(ub,dtype=np.int64)
    assert ids.max()<n
    eqn=np.array(eq)
    print("case",linecap,[(name(s),v) for s,v in fix.items()],"automorphisms",len(G),
          "variables",n,"rows",len(rhs),"moment size",len(inds),flush=True)
    for it in range(15):
        if monotonic()>end-1:return "budget"
        A=coo_matrix((np.array(V,dtype=np.int64),(R,C)),shape=(len(rhs),n)).tocsr()
        eqn=np.array(eq);r0=np.array(rhs,dtype=np.int64)
        a=A[~eqn];e=A[eqn];ar=r0[~eqn];er=r0[eqn]
        slack=np.zeros(len(rhs),dtype=np.int64);slack[target:target+2]=-1
        aa=hstack((a,csr_matrix(slack[~eqn,None])),format="csr")
        ee=hstack((e,csr_matrix((len(er),1))),format="csr")
        res=linprog([0]*n+[1],A_ub=aa,b_ub=ar,A_eq=ee,b_eq=er,bounds=(0,None),method="highs",
                    options={"time_limit":max(.2,min(22,end-monotonic()))})
        if not res.success:return "LP-limit-"+str(res.status)
        if res.fun>1e-8:
            for d in (10000,10000000):
                za=np.maximum(0,np.rint(-d*res.ineqlin.marginals)).astype(np.int64)
                ze=np.rint(-d*res.eqlin.marginals).astype(np.int64)
                # Switch to arbitrary-precision products for certificate.
                combo=np.zeros(n,dtype=object);num=0
                for mat,rv,z in ((a,ar,za),(e,er,ze)):
                    for j in np.flatnonzero(z):
                        coef=int(z[j]);num+=coef*int(rv[j])
                        for l in range(mat.indptr[j],mat.indptr[j+1]):
                            combo[mat.indices[l]]+=coef*int(mat.data[l])
                num+=sum(max(0,-v)*int(h) for v,h in zip(combo,ub))
                if num<0:return ("closed",it,num,d)
            return "dual-rounding"
        vals=np.r_[res.x[:n],0.,1.]
        A0=np.zeros((len(inds),len(inds)))
        A0[ii,jj]=vals[ids];A0[jj,ii]=vals[ids]
        w,v=np.linalg.eigh(A0)
        if it in (0,3,8):print(" iteration",it,"minimum eigenvalue",round(w[0],5),flush=True)
        if w[0]>-1e-7:return "open-PSD"
        old=len(rhs)
        for k in range(min(25,len(w))):
            if w[k]>-1e-6:break
            vec=np.rint(24*v[:,k]/np.max(abs(v[:,k]))).astype(np.int64)
            weights=vec[ii]*vec[jj]*np.where(ii==jj,1,2)
            if np.dot(weights,vals[ids])>=-1e-6:continue
            add(zip(ids,-weights))
        if len(rhs)==old:return "open-no-cut"
    return "open-iteration-cap"

start=monotonic()
cases=[(3,{mask("26"):6},60),(3,{},72),(2,{},44)]
# If unconditional relaxation stays open, test all tallest-plane orbits
# with no line > 3 and a tallest plane fixed to height six.
cases += [(3,{mask(s):6},16) for s in ("2468","135","1256","123","124")]
for cap,fix,secs in cases:
    if monotonic()>start+260:break
    print("result",cap,[(name(s),b) for s,b in fix.items()],
          run(cap,fix,min(start+275,monotonic()+secs)),"elapsed",round(monotonic()-start,1),flush=True)
```
