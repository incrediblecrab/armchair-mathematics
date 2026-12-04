```python
import numpy as np
from fractions import Fraction as F
from math import lcm
from scipy.optimize import linprog

def representatives():
    G = [[0]]
    for _ in range(4):
        G = [p+[i^j for i in p] for p in G for j in range(1,16) if j not in p]
    G = np.array(G,np.uint32)
    inv = np.argsort(G,axis=1).astype(np.uint32)
    def images(m,p):
        out = np.zeros(len(p),np.uint32)
        for i in range(16):
            if int(m)>>i&1: out |= np.uint32(1)<<p[:,i]
        return out
    def move(m,p):
        out = np.zeros_like(m)
        for i,j in enumerate(p): out |= ((m>>i)&1)<<int(j)
        return out
    reps,stab=[],[]
    base=np.full(65536,-1,dtype=int)
    back=np.zeros(65536,dtype=int)
    for m in range(0,65536,2):
        if base[m]>=0: continue
        orb=images(m,G)
        v,ind=np.unique(orb,return_index=True)
        base[v]=len(reps); back[v]=ind
        reps.append(m); stab.append(G[orb==m])
    all16=np.arange(65536,dtype=np.uint32)
    tr=all16.copy()
    for a in range(1,16): tr=np.minimum(tr,move(all16,[i^a for i in range(16)]))
    cand=np.unique(tr)
    label=np.full((len(reps),65536),-1,dtype=int)
    ext=[]
    for k,H in enumerate(stab):
        lut=label[k]
        for h in cand:
            if lut[h]>=0: continue
            lut[tr[images(h,H)]]=int(h)
            ext.append(reps[k]|(int(h)<<16))
        lut[:]=lut[tr]
    ext=np.array(ext,np.uint32)
    canon=ext.copy()
    for a in range(1,32):
        p=[0]
        for j in range(1,32):
            if (a&j).bit_count()%2==0 and j not in p: p += [j^i for i in p]
        z=next(j for j in range(1,32) if (a&j).bit_count()%2)
        m=move(ext,np.argsort(p+[z^i for i in p]))
        lo,hi=m&65535,m>>16
        b=base[lo]; pm=inv[back[lo]]
        h=np.zeros_like(hi)
        for i in range(16): h |= ((hi>>i)&1)<<pm[:,i]
        canon=np.minimum(canon,np.array(reps,np.uint32)[b] | (label[b,h].astype(np.uint32)<<16))
    return np.unique(canon)

def bases():
    H,Z,S=[],[],[]
    def visit(s,h,z):
        if s:
            H.append(sum(1<<j for j in h)); Z.append(1<<z); S.append(s+[0]*(5-len(s)))
        for j in range(s[-1]+1 if s else 1,32):
            if j not in h: visit(s+[j],h+[i^j for i in h],z^j)
    visit([],[0],0)
    return np.array(H,np.uint32),np.array(Z,np.uint32),np.array(S,np.uint8)

R=representatives()
assert len(R)==1372
H,Z,S=bases()
x=np.arange(32)
caps=[(1,1),(1,2),(1,3),(2,3),(2,5)]
base={c:[F(0)]*32 for c in caps}
for m in map(int,R):
    h=m.bit_count()
    if not h: continue
    g=(m>>x)&1
    s=S[(m&H)==Z]
    D=(g[x[:,None]^x[None,:]]!=g[:,None]).astype(np.int8)
    C=D[:,s].sum(axis=2,dtype=np.int8)
    for c in caps:
        limits=np.where(g,c[1],c[0])
        sol=linprog(limits,A_ub=-C.T,b_ub=-np.ones(len(s)),method="highs")
        assert sol.success
        y=[F(float(z)).limit_denominator(10**7) for z in sol.x]
        den=lcm(*(q.denominator for q in y))
        a=np.array([int(q*den) for q in y],dtype=object)
        assert min(a)>=0 and min(a@C)>=den
        base[c][h]=max(base[c][h],F(int(a@limits),den))

# For h true syndromes, d_b=2j_b-h where j_b counts true syndromes
# in ker(b). Among b!=0 the first three moments are N-1,-h,h(N-h).
# q <= B(j_b) + cut_b - redund_b, where redund counts, per block,
# the number of cut types beyond the first. Weight by d_b^2 and sum.
# Each minimal k-block spans a flat with exactly one true point.
# Parseval over the cosets says every restriction pattern b|span has
# spectral mass >= N/2^k (including the trivial character if needed).
# Thus summed redundancy >= N*(k/2-1+2^-k) >= N/4 for k>=2.
# Summed cut is N/2 times the one-side total crossing incidence.
def next_bounds(B,c):
    u0,u1=c
    N=2*len(B)
    out=[F(0)]
    for h in range(1,N):
        J=list(range(max(0,h-N//2),min(N//2-1,h)+1))
        d=[2*j-h for j in J]
        V=h*(N-h)
        rhs=[N-1,-h,V]
        val=[z*z*B[j] for z,j in zip(d,J)]
        # Upper quadratic majorant of d^2 B(j), exact after correcting
        # its constant for the worst residual (no optimality assumed).
        A=np.array([[1,z,z*z] for z in d],dtype=float)
        lp=linprog(rhs,A_ub=-A,b_ub=-np.array(val,float),
                   bounds=[(None,None)]*3,method="highs")
        assert lp.success
        a,b,e=[F(float(v)).limit_denominator(10**8) for v in lp.x]
        a=max(v-b*z-e*z*z for v,z in zip(val,d))
        gain=(N-1)*a-h*b+V*e
        edges=min(h*u1,(N-h)*u0)
        bound=(gain+F(N*edges,2)+F(N*u0,4))/(V+F(N,4))
        out.append(min(bound,F(edges+u0,2)))
    return out

for c,B in base.items():
    for r in range(5,9):
        val=max(B)
        print("caps",c,"rank",r,"max q/u1 <=",round(float(val/c[1]),7),
              "argmax h",B.index(val),"q <=",str(val),flush=True)
        if r<8: B=next_bounds(B,c)
```
