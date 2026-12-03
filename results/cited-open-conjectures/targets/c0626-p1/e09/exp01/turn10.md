```python
import base64, itertools as it, math, time, zlib
from collections import Counter
import numpy as np

# Independent exhaustiveness check: keep the affine basis marked throughout.
# Generate barycentric matrices row-by-row, with no basis exchanges, pruning
# ancestors, or reliance on the previous list of raw orbits.
enc = {
3:"c-oU>kYZqG5M>Z!0007h0A>",
4:"c-qrouwrmvaAFXH(*8geh-Qb<Dp1;o!5&PTGgyLYVFq<D?ZzO=paG;^pyFH%ykNdFPzQ+Chw^zCR2leyv^aw;SOx&>NDJW",
5:"c-k$GtqKBB5Jo5X24XO2@rQi@*`yfEnhk;=Y>{19kQFouR-<4tY4Imp7Q<@Lwm}dSL==1s?;N%qKIR_2JF}CcoTUy!xPgO&fng1nnRrQ7eqksUrp2rBfH{GAoGU!R863kR{u9n+1w9(HyFfz)GY21-v3YHYjql=r$R%>dY!nzr>2g6#TLWi=6PXJ%D=#<^Y-6UOZFbaVWt9sea)+(f>@y_~Y2MSEqVvaO3A4;^(C76|f0N0J$(BhE`uyTZ-(*MLhF!Sejz1^He>e",
6:"c-nJd3S!D&3}UKd2x3~#^qJukkR1TT6+nIxV+P}TplmsiznAed!&8RO3=BZ_RG=O)pu8`TE(P*Efa;b5)y0F<0!^`Cy2g~ic#UZ-kp2Wzw*@F31ymOXr0sxsGZ5zi)m;SQB|tTMfI8cN>I#77Xfmv4S_c#Z02!1fQ2",
7:"c-p(k^o`Aeg_om=LzX>>ql*IoChG&!",
}
def geo(d):
    p=3**np.arange(d)
    v=np.arange(3**d)[:,None]//p%3
    a=np.zeros((len(v),len(v)),np.int16)
    for i,k in enumerate(p):
        x=v[:,i].astype(np.int16); a+=(x[:,None]+x)%3*np.int16(k)
    return p,v,a,(-v%3@p).astype(np.int16)

def invert(M):
    s=len(M)
    T=np.column_stack((M,np.eye(s,dtype=int)))
    for i in range(s):
        nz=np.flatnonzero(T[i:,i])
        if not len(nz): return None
        j=i+nz[0]; T[[i,j]]=T[[j,i]]
        row=T[i]*T[i,i]%3
        T=(T-T[:,i,None]*row)%3; T[i]=row
    return T[:,s:]

def marked_certificates(d,extras):
    s=d+1; p=8-d; radix=3**np.arange(p)
    cert=set()
    for ext in extras:
        u=(0,*P,*ext)
        coords=V[list(u)]
        C=np.column_stack(((1-coords.sum(1))%3,coords)).T
        for J in it.combinations(range(9),s):
            inv=invert(C[:,J])
            if inv is None: continue
            F=inv@C[:,[i for i in range(9) if i not in J]]%3
            sig=(F==0).sum(0)*(s+1)+(F==1).sum(0)
            for perm in it.permutations(range(p)):
                if any(sig[x]>sig[y] for x,y in zip(perm,perm[1:])): continue
                cert.add(tuple(sorted(F[:,perm]@radix)))
    return cert

def matrices(d,m):
    s=d+1; p=m-s
    if not p:
        yield np.zeros((1,s),int),np.array([[0,*P]],np.int16)
        return
    rad=3**np.arange(p)
    digits=np.arange(3**p)[:,None]//rad%3
    head=it.combinations_with_replacement(range(len(digits)),d)
    while block:=list(it.islice(head,8192)):
        B=np.array(block)
        tail=(1-digits[B].sum(1))%3@rad
        mask=B[:,-1]<=tail
        if not mask.any(): continue
        K=np.column_stack((B[mask],tail[mask]))
        F=digits[K]
        sig=(F==0).sum(1)*(s+1)+(F==1).sum(1)
        ix=(np.diff(sig,axis=1)>=0).all(1)
        if not ix.any(): continue
        K=K[ix]; extra=P@F[ix,1:,:]
        U=np.column_stack((np.broadcast_to([0,*P],(len(K),s)),extra)).astype(np.int16)
        nrep=(np.diff(np.sort(U,axis=1),axis=1)==0).sum(1)
        good=nrep<=(1 if m==9 else 0)
        for k in range(s,m):
            for i,j in it.combinations(range(k),2):
                good&=N[A[U[:,i],U[:,j]]]!=U[:,k]
        if good.any(): yield K[good],U[good]

def passes_triple_prunes(u):
    seq=list(map(int,u))*2
    for c,m in Counter(seq).items():
        if m<3: continue
        rem=[x for x in seq if x!=c]
        tests=[(j,(0,c,N[c])[j%3],rem) for j in range(6-m,m+2)]
        tests.extend((j,0,rem+[c]*(m-3)) for j in (3,6))
        for t,target,avail in tests:
            # Enumerate indices directly; no sumset-DP pruning.
            z=np.zeros(1,np.int16); vals=[np.array(avail,np.int16)]
            for I in it.combinations(avail,t):
                s=0
                for x in I: s=A[s,x]
                if s==target: return False
    return True

start=time.monotonic()
mins={m:np.full(m+1,10000,int) for m in range(1,10)}
for d in range(8):
    P,V,A,N=geo(d)
    cert=set(); actual=set(); raw=0; check=0
    if d>=3:
        e=np.frombuffer(zlib.decompress(base64.b85decode(enc[d])),'<u2').reshape(-1,8-d)
        cert=marked_certificates(d,e)
    maxm=[1,2,4,9,9,9,9,9][d]
    for m in range(d+1,maxm+1):
        for K,U in matrices(d,m):
            # For auxiliary cap bounds, only use genuinely distinct points.
            distinct=(np.diff(np.sort(U,axis=1),axis=1)!=0).all(1)
            for rows in np.array_split(U[distinct],max(1,(distinct.sum()+127)//128)):
                if not len(rows): continue
                S=np.zeros((len(rows),1),np.int16)
                for x in rows.T: S=np.column_stack((S,A[x[:,None],S]))
                sizes=np.array([i.bit_count() for i in range(1<<m)])
                for j in range(m//2+1):
                    a=np.sort(S[:,sizes==j],axis=1)
                    lo=int(1+(np.diff(a,axis=1)!=0).sum(1).min())
                    mins[m][j]=mins[m][m-j]=min(mins[m][j],lo)
            if m!=9: continue
            raw+=len(K)
            # N15(U^2)=0 iff no three omitted indices sum to sigma(U^2).
            h=np.zeros(len(K),np.int16)
            for x in U.T: h=A[h,N[x]]
            keep=np.ones(len(K),bool)
            for i,j in it.permutations(range(9),2):
                keep &= A[N[U[:,i]],U[:,j]]!=h
            for i,j,k in it.combinations(range(9),3):
                keep &= A[A[U[:,i],U[:,j]],U[:,k]]!=h
            for key,u0 in zip(K[keep],U[keep]):
                check+=1
                if passes_triple_prunes(u0): actual.add(tuple(key))
    if d>=3:
        print("dimension",d,"marked codes before core-15 test",raw,
              "after core-15 test",check,"open",len(actual),
              "missing from earlier orbit list",len(actual-cert),
              "spurious from earlier orbit list",len(cert-actual),
              "elapsed",round(time.monotonic()-start,1),flush=True)
        assert actual==cert

print("independent cap restricted-sum minima, m=1..9:",
      [mins[m].tolist() for m in range(1,10)],flush=True)
```
