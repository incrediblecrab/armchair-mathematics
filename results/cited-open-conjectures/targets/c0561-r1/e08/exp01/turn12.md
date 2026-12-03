```python
import itertools, math, time
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Strengthen the universal b relaxation. All ways of restricting a random
# six-fiber to a five-face must have the same orbit law at fixed outside rank.
# Two comparable six-fibers must admit a coupling with
# down(G_high) contained in the complement of up(G_low). Separate this
# stochastic-dominance condition by min cuts in the orbit lattice of ideals.
start=time.monotonic()
pc=int.bit_count
C=math.comb
def mask(it):return sum(1<<int(i) for i in it)
def orbit_tools(n):
    V=range(1<<n); w=(1<<n)//8; perms=list(itertools.permutations(range(n)))
    lut=np.empty((w,256,len(perms)),dtype=np.uint64)
    for j,p in enumerate(perms):
        f=[sum(1<<p[i] for i in range(n) if x>>i&1) for x in V]
        for k in range(w):
            v=[0]
            for x in f[8*k:8*k+8]:v += [a | (1<<x) for a in v]
            lut[k,:,j]=v
    def canon(xs):
        a=np.array(xs,dtype=np.uint64); result=np.empty(len(a),np.uint64)
        for j in range(0,len(a),256):
            b=a[j:j+256];u=lut[0,(b&255).astype(int)].copy()
            for k in range(1,w):u |= lut[k,((b>>(8*k))&255).astype(int)]
            result[j:j+256]=u.min(axis=1)
        return result
    return canon
can=orbit_tools(6);can5=orbit_tools(5)
V=range(64);full=(1<<64)-1
inc=[mask(y for y in V if x&y not in (x,y)) for x in V]
gs=[];level={0}
while level:
    gs.extend(sorted(level))
    nxt=set()
    for g in level:
        a=g;P=full
        while a:
            z=a&-a;a-=z;P&=inc[z.bit_length()-1]
        while P:
            z=P&-P;P-=z;nxt.add(g|z)
    level=set(map(int,can(list(nxt))))
N=len(gs);assert N==16353
G=np.array(gs,dtype=np.uint64); inv={g:i for i,g in enumerate(gs)}
size=np.array(list(map(pc,gs)),np.int32)
down=G.copy();up=G.copy()
for i in range(6):
    h=np.uint64(mask(x for x in V if x>>i&1))
    down|=(down&h)>>(1<<i);up|=(up&~h)<<(1<<i)
def maxima(d):
    u=d.copy()
    for i in range(6):
        h=np.uint64(mask(x for x in V if x>>i&1))
        u &= ~((d&h)>>(1<<i))
    return u
free=np.array([inv[int(g)] for g in can(maxima(~up))],int)
assert len(set(free))==N and np.all(maxima(down)==G)
hi=[];lo=[]
for x in V:
    j=np.flatnonzero((G>>x)&1)
    target=can(maxima(down[j] ^ (np.uint64(1)<<x)))
    hi.extend(map(int,j));lo.extend(inv[int(g)] for g in target)
edges=sorted(set(zip(hi,lo)));hi,lo=map(np.array,zip(*edges))
print("six-point ideal orbits and downward covers",N,len(hi),flush=True)

# Five-face histograms. Columns correspond to six-fiber orbits, and sum to 6.
face=[]
for bit in (0,1):
    arr=[]
    for i in range(6):
        g=np.zeros(N,np.uint64)
        for x in range(32):
            low=x&((1<<i)-1)
            y=low|((x^low)<<1)|(bit<<i)
            g|=((G>>y)&1)<<x
        arr.append(can5(g))
    face.append(np.array(arr))
V5=sorted(set(map(int,np.concatenate(face,axis=None))));assert len(V5)==210
face=[np.array([(a==z).sum(axis=0) for z in V5],np.int8) for a in face]

S=np.zeros((N,64),np.int8)
for x in V:
    sh=np.ones(N,bool)
    for t in V:
        if t&~x==0:sh&=(G&np.uint64(mask(y for y in V if y&x==t)))!=0
    S[:,x]=((up>>x)&1)+2*((down>>x)&1)+4*sh
def swap(q):return q%8*8+q//8
def dec(q):return tuple(int(bool(w&i)) for w in divmod(q,8) for i in (1,2,4))
def enc(l,h,s,L,H,S):return 8*(l+2*h+4*s)+L+2*H+4*S
def out(q0,q1,s):
    a,b,u,A,B,U=dec(q0);e,f,v,E,F,V=dec(q1)
    if a*f or A*F:return ()
    mx=(A|E)&(b|f);mn=mx if s<=1 else u|v
    return tuple(enc(a,b|f,w,A|E,F,U&V) for w in range(mn,mx+1))
states={};hist={};pairs={}
for s in range(7):
    arr=np.column_stack([8*S[:,x]+S[:,63^x] for x in V if pc(x)==s])
    states[6,s]=sorted(map(int,np.unique(arr)))
    if s<=3:
        for q in states[6,s]:hist[s,q]=(arr==q).sum(axis=1)
for m in range(6,9):
    for j in range(m+2):states[m+1,j]=set()
    for s in range(m+1):
        ps=[]
        for a,b in itertools.product(states[m,s],repeat=2):
            O=out(a,b,s);I=tuple(swap(q) for q in out(swap(a),swap(b),m-s))
            if O and I:ps.append((a,b,O,I));states[m+1,s].update(O);states[m+1,s+1].update(I)
        pairs[m,s]=ps
    for j in range(m+2):states[m+1,j]=sorted(states[m+1,j])

n=0;roots={};rr=[];cc=[];dd=[];rhs=[]
def new():
    global n
    n+=1;return n-1
def root(m,k,s,q):
    if 2*s>m:s,q=m-s,swap(q)
    key=m,k,s,q
    if key not in roots:roots[key]=new()
    return roots[key]
def eq(items,b=0):
    i=len(rhs);rhs.append(b)
    for j,w in items:rr.append(i);cc.append(j);dd.append(w)
for m in range(6,9):
    for k in range(9-m):
        for s in range(m//2+1):
            if 2*s==m:
                for q in states[m,s]:
                    if q<swap(q):
                        for kk in (k,k+1):
                            eq([(root(m,kk,s,q),1),(root(m,kk,s,swap(q)),-1)])
            gs0=[defaultdict(list) for _ in range(4)]
            for a,b,O,I in pairs[m,s]:
                j=new();gs0[0][a].append(j);gs0[1][b].append(j)
                for pos,opts in ((2,O),(3,I)):
                    if len(opts)==1:gs0[pos][opts[0]].append(j)
                    else:
                        ids=[new() for q in opts]
                        eq([(y,1) for y in ids]+[(j,-1)])
                        for y,q in zip(ids,opts):gs0[pos][q].append(y)
            for i,(mm,kk,ss) in enumerate(((m,k,s),(m,k+1,s),(m+1,k,s),(m+1,k,s+1))):
                for q in states[mm,ss]:
                    eq([(d,1) for d in gs0[i][q]]+[(root(mm,kk,ss,q),-1)])
scale=new();base=[]
for k in range(4):
    ids=np.arange(n,n+N);n+=N;base.append(ids)
    eq([(i,1) for i in ids]+[(scale,-1)])
    for (s,q),h in hist.items():
        eq([(ids[j],int(h[j])) for j in np.flatnonzero(h)]+[(root(6,k,s,q),-C(6,s))])
for k in range(3):
    for u,v in zip(face[1],face[0]):
        eq([(base[k][j],int(u[j])) for j in np.flatnonzero(u)]+
           [(base[k+1][j],-int(v[j])) for j in np.flatnonzero(v)])
eq([(root(9,0,4,q),126) for q in states[9,4] if dec(q)[2] and not dec(q)[0] and not dec(q)[4]],1)
M=sparse.coo_matrix((np.array(dd,np.int32),(rr,cc)),shape=(len(rhs),n)).tocsc()
b=np.array(rhs,np.int64);c=np.zeros(n,np.int64)
for s,w in enumerate((252,224,189,144,84)):
    for q in states[9,s]:
        if dec(q)[2]:c[root(9,0,s,q)]+=C(9,s)*w
for k,ids in enumerate(base):c[ids]=-252*C(3,k)*size
keep=np.ones(n,bool)
for ids in base:keep[ids]=(size<=1)|(size>=19)
# Seed with restrictions of the two extremal profiles and complete layers.
for k,ids in enumerate(base):
    for r in range(7):keep[ids[inv[mask(x for x in V if pc(x)==r)]]]=True
    for r in range(7):
        for s in range(r):
            g=mask(x for x in V if (pc(x&31)==r if not x&32 else pc(x&31)==s))
            keep[ids[inv[int(can([g])[0])]]]=True

def hall(ml,mh):
    scale0=sum(mh)
    if scale0<=1e-12:return []
    fac=5e7/scale0
    mu=np.zeros(N);mu[free]=ml
    f=np.rint(fac*(mu-mh)).astype(np.int64)
    a=np.flatnonzero(f>0);z=np.flatnonzero(f<0)
    src=N;sink=N+1
    cap=sparse.coo_matrix((np.r_[np.full(len(hi),10**8),f[a],-f[z]],
                (np.r_[hi,np.full(len(a),src),z],np.r_[lo,a,np.full(len(z),sink)])),
                shape=(N+2,N+2)).tocsr()
    flow=maximum_flow(cap,src,sink)
    rem=cap-flow.flow;rem.eliminate_zeros()
    dest=breadth_first_order(rem,src,directed=True,return_predecessors=False)
    upset=np.ones(N+2,bool);upset[dest]=False;u=upset[:N]
    return [u] if mh[u].sum()-ml[u[free]].sum()>1e-8 else []
cuts=[];seen=set()
U=sparse.csc_matrix((0,n),dtype=np.int32)
print("consistency LP",M.shape,M.nnz,"setup",round(time.monotonic()-start,1),flush=True)
rng=np.random.default_rng(108)
for it in range(100):
    rem=278+start-time.monotonic()
    if rem<2:break
    res=linprog(c[keep],A_eq=M[:,keep],b_eq=b,A_ub=U[:,keep] if cuts else None,
                b_ub=np.zeros(len(cuts)) if cuts else None,bounds=(0,None),method="highs-ds",
                options={"time_limit":rem})
    if not res.success:print(res.message,flush=True);break
    y=res.eqlin.marginals;z=res.ineqlin.marginals
    gap=M.T@y-c
    if cuts:gap+=U.T@z
    mx=float(gap.max())
    print(it,"objective",round(res.fun,9),"pricing gap",round(mx,6),"cuts",len(cuts),
          "active columns",int(keep.sum()),"seconds",round(time.monotonic()-start,1),flush=True)
    if mx<1e-6 or it%4==0:
        # Valid bound even for a nonoptimal dual. Every normalized genuine H
        # has <=1 mass on each base block or joint-root event; use integer
        # rounding and a conservative sum over *all* positive reduced costs.
        den=10**7
        Y=np.rint(y*den).astype(np.int64)
        Z=np.minimum(np.rint(z*den).astype(np.int64),0) if cuts else np.array([],np.int64)
        residual=M.T@Y-den*c
        if cuts:residual+=U.T@Z
        penalty=sum(map(int,np.maximum(residual[:base[0][0]],0)))
        penalty+=sum(max(0,int(np.max(residual[ids]))) for ids in base)
        bd=Q(int(Y[-1])-penalty,den)
        print("integer-verified universal lower bound",bd,flush=True)
    if mx>=1e-6:
        for ids in base:
            bad=ids[(gap[ids]>1e-7)&~keep[ids]]
            if len(bad):
                add=np.r_[bad[np.argsort(gap[bad])[-60:]],rng.choice(bad,min(25,len(bad)),replace=False)]
                keep[add]=True
    else:
        xx=np.zeros(n);xx[keep]=res.x
        added=[]
        for i,j in itertools.combinations(range(4),2):
            for u in hall(xx[base[i]],xx[base[j]]):
                key=i,j,u.tobytes()
                if key in seen:continue
                seen.add(key);cuts.append(key)
                cols=np.r_[base[i][u[free]],base[j][u]]
                weights=np.r_[-np.ones(u[free].sum(),np.int32),np.ones(u.sum(),np.int32)]
                added.append(sparse.csr_matrix((weights,(np.zeros(len(cols),int),cols)),shape=(1,n)))
        if not added:
            print("no separated orbit Hall cuts remain",flush=True);break
        U=sparse.vstack([U]+added,format="csc")
```
