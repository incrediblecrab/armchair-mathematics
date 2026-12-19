```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import itertools, math, json, zlib, base64
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog

# Extract a portable integer certificate. Use only flags containing an
# induced one-edge triple: every such flag vanishes on complete tripartite
# graphs. Seek positive row slack off that family, so rounding is rigorous.
graphs = [g for g in nx.graph_atlas_g() if len(g)==6 and
          max(map(len,nx.find_cliques(g)))<=3]
A = np.array([nx.to_numpy_array(g,dtype=np.int64) for g in graphs])
N=len(A)
perm=np.array(list(itertools.permutations(range(6))))
D=A[:,perm[:,:,None],perm[:,None,:]]
def code(pos):
    out=np.zeros((N,720),dtype=np.int64)
    for h,(i,j) in enumerate(itertools.combinations(pos,2)):
        out+=D[:,:,i,j]<<h
    return out
def bad(mask,k):
    e={pair:(int(mask)>>h)&1 for h,pair in enumerate(itertools.combinations(range(k),2))}
    return any(sum(e[p] for p in itertools.combinations(s,2))==1
               for s in itertools.combinations(range(k),3))
nontrip=np.array([bad(v,6) for v in code(range(6))[:,0]])
u=np.array([0,1,-1,0])
z=np.array([5,4,4,-8])
B=48*np.outer(u,u)+np.outer(z,z)
def term(a,b):
    q=2*D[:,:,a,4:6]+D[:,:,b,4:6]
    return 96*D[:,:,4,5]+B[q[:,:,0],q[:,:,1]]
rhs=(D[:,:,0,1]*D[:,:,2,3]*(4096-term(0,1)*term(2,3))).sum(1)
assert np.all(rhs[~nontrip]==0)
blocks=[]
for k in range(5):
    e=(6-k)//2
    roots=code(range(k))
    reps=np.minimum.reduce([code(p) for p in itertools.permutations(range(k))])
    def flag(extra):
        return np.minimum.reduce([code((*range(k),*p)) for p in itertools.permutations(extra)])
    f,g=flag(range(k,k+e)),flag(range(k+e,k+2*e))
    for typ in np.unique(reps):
        ok=(roots==typ)
        ids=[int(v) for v in np.unique(f[ok]) if bad(v,k+e)]
        if not ids: continue
        a,b=np.where(ok & np.isin(f,ids) & np.isin(g,ids))
        d=len(ids)
        ent=(a*d+np.searchsorted(ids,f[a,b]))*d+np.searchsorted(ids,g[a,b])
        M=np.bincount(ent,minlength=N*d*d).reshape(N,d,d)
        assert np.array_equal(M,M.transpose(0,2,1)) and not M[~nontrip].any()
        blocks.append((k,int(typ),ids,M))
four=np.minimum.reduce([code(p) for p in itertools.permutations(range(4))])
dense={int(h):((four==h)*(9*D[:,:,4,5]-4)).sum(1) for h in np.unique(four) if bad(h,4)}
assert all(not col[~nontrip].any() for col in dense.values())
print("nontripartite rows",sum(nontrip),"block dimensions",[len(b[2]) for b in blocks],
      "possible density columns",sorted(dense),flush=True)

columns=[]; labels=[]; directions=set()
def add(col,typ,u=None):
    v=tuple(map(int,col[nontrip]))
    gcd=math.gcd(*v)
    if not gcd: return
    v=tuple(x//gcd for x in v)
    if v in directions: return
    directions.add(v)
    columns.append(v); labels.append((typ,u,gcd))
for idx,(k,typ,ids,M) in enumerate(blocks):
    d=len(ids)
    for size in (1,2,3):
        for inds in itertools.combinations(range(d),size):
            for signs in itertools.product((1,-1),repeat=size-1):
                v=np.zeros(d,dtype=np.int64); v[list(inds)]=(1,*signs)
                add((M@v)@v,idx,v)

R=rhs[nontrip]; rs=max(abs(R))
def solve():
    Q=np.array(columns,dtype=np.int64).T
    scales=np.maximum(1,abs(Q).max(0))
    mat=np.column_stack([Q/scales,np.ones(len(R))])
    ans=linprog(np.r_[np.zeros(len(columns)),-1],A_ub=mat,b_ub=R/rs,
                bounds=[(0,None)]*len(columns)+[(None,None)],method="highs",
                options=dict(dual_feasibility_tolerance=1e-9,primal_feasibility_tolerance=1e-9))
    if not ans.success: raise RuntimeError(ans.message)
    return ans,scales

def augment(weights):
    old=len(columns)
    for idx,(_,_,_,M) in enumerate(blocks):
        eig,V=np.linalg.eigh(np.einsum("i,ijk->jk",weights,M[nontrip]))
        for j in np.flatnonzero(eig< -1e-8):
            v=V[:,j]/np.max(abs(V[:,j]))
            for s in (3,12,60):
                w=np.rint(s*v).astype(np.int64)
                col=(M@w)@w
                if col[nontrip]@weights< -1e-9:
                    add(col,idx,w)
    return len(columns)-old

def portable(sol,scales):
    grams=[np.zeros(M.shape[1:]) for _,_,_,M in blocks]
    mul={h:0. for h in dense}
    for l in np.flatnonzero(sol.x[:-1]>0):
        idx,u,gcd=labels[l]
        value=sol.x[l]*rs/(scales[l]*gcd)
        if u is None: mul[-idx-1]+=value
        else: grams[idx]+=value*np.outer(u,u)
    # Exact PSD check by fraction-free symmetric elimination; handle zero pivots.
    def psd(G):
        M=sp.Matrix(G)
        while M.rows:
            if M[0,0]<0 or (M[0,0]==0 and any(M[0,:])): return False
            if M[0,0]==0: M=M[1:,1:]; continue
            M=M[0,0]*M[1:,1:]-M[1:,0]*M[0,1:]
            g=math.gcd(*(int(x) for x in M))
            if g>1: M=M.applyfunc(lambda x:x//g)
        return True
    for den in (1,2,4,8,16,32,64,128,256,512,1024,4096,65536,1048576):
        cert=[]; res=rhs.astype(object)*den
        for idx,(G,(k,t,ids,M)) in enumerate(zip(grams,blocks)):
            if not np.any(G): continue
            H=np.rint(G*den).astype(np.int64)
            # Round on the actually used indices, then add a small diagonal
            # correction only if exact PSD was lost.
            I=np.flatnonzero(np.any(H!=0,axis=1))
            if not len(I): continue
            H=H[np.ix_(I,I)]
            if not psd(H):
                diag=max(1,math.ceil(-np.linalg.eigvalsh(H)[0]+1e-7))
                H=H+diag*np.eye(len(I),dtype=np.int64)
                if not psd(H): raise ArithmeticError("PSD rounding")
            cids=[ids[i] for i in I]
            res-=np.sum(M[:,I][:,:,I].astype(object)*H,axis=(1,2))
            cert.append([k,t,cids,H[np.triu_indices(len(I))].tolist()])
        dcert=[]
        for h,y in mul.items():
            coef=round(den*y)
            if coef:
                assert coef>0
                res-=coef*dense[h].astype(object)
                dcert.append([h,coef])
        if min(res[nontrip])<=0 or np.any(res[~nontrip]!=0): continue
        data=[den,cert,dcert]
        packed=base64.b85encode(zlib.compress(json.dumps(data,separators=(",",":")).encode(),9)).decode()
        print("EXACT portable proof: denominator",den,"PSD blocks",len(cert),
              "density multipliers",dcert,"minimum nontripartite row slack numerator",
              min(res[nontrip]),"max",max(res),"nontripartite zeros",sum(res[nontrip]==0))
        print("encoding: base85(zlib(JSON([den, [[root size,root mask,canonical flag IDs,"
              "row-major upper triangle],...], [[canonical 4-mask, coefficient],...]])))")
        print("CERT",packed,flush=True)
        return True
    return False

done=False
for use_dense in (False,True):
    if use_dense:
        for h,col in dense.items(): add(col,-h-1)
    for step in range(30):
        sol,scales=solve(); margin=sol.x[-1]
        if step%5==0 or margin>1e-7:
            print("density allowed",use_dense,"iteration",step,"columns",len(columns),
                  "minimum scaled row slack",margin,flush=True)
        if margin>1e-7 and portable(sol,scales):
            done=True; break
        if not augment(-sol.ineqlin.marginals): break
    if done: break
if not done:
    print("Strict-slack extraction unsuccessful; turn 8's exact zero-slack certificate is unaffected.")
```
