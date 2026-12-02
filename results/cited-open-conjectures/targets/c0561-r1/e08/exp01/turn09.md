```python
import itertools, math, time
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Couple exact fibers one coordinate at a time. For a root X record, on BOTH
# X and its complement, (some member is contained in it, some member contains
# it, it is shattered). No assumption that its trace is an antichain.
start=time.monotonic()
pc=int.bit_count
C=math.comb
def mask(it): return sum(1<<int(i) for i in it)
V=range(64); full=(1<<64)-1
inc=[mask(y for y in V if x&y not in (x,y)) for x in V]
lut=np.empty((8,256,720),dtype=np.uint64)
for j,p in enumerate(itertools.permutations(range(6))):
    f=[sum(1<<p[i] for i in range(6) if x>>i&1) for x in V]
    for k in range(8):
        v=[0]
        for x in f[8*k:8*k+8]:v += [a | (1<<x) for a in v]
        lut[k,:,j]=v
G=[]; level={0}
while level:
    G.extend(sorted(level))
    nxt=set()
    for a0 in level:
        a=a0; avail=full
        while a:
            b=a&-a;a-=b;avail&=inc[b.bit_length()-1]
        while avail:
            b=avail&-avail;avail-=b;nxt.add(a0|b)
    Z=np.fromiter(nxt,dtype=np.uint64);level=set()
    for j in range(0,len(Z),256):
        a=Z[j:j+256];u=lut[0,(a&255).astype(int)].copy()
        for k in range(1,8):u|=lut[k,((a>>(8*k))&255).astype(int)]
        level.update(map(int,u.min(axis=1)))
assert len(G)==16353
G=np.array(G,dtype=np.uint64)
size=np.array([pc(int(g)) for g in G],dtype=np.int32)
S=np.zeros((len(G),64),np.int8)
for x in V:
    lo=(G&np.uint64(mask(y for y in V if y&x==y)))!=0
    hi=(G&np.uint64(mask(y for y in V if y&x==x)))!=0
    sh=np.ones(len(G),bool)
    for t in V:
        if t&~x==0:sh&=(G&np.uint64(mask(y for y in V if y&x==t)))!=0
    S[:,x]=lo+2*hi+4*sh
def swap(q):return (q%8)*8+q//8
def decode(q):
    u,v=divmod(q,8)
    return tuple(int(bool(w&i)) for w in (u,v) for i in (1,2,4))
def encode(l,h,s,L,H,S):return 8*(l+2*h+4*s)+L+2*H+4*S
states={};hist={}
for s in range(7):
    arr=np.column_stack([8*S[:,x]+S[:,63^x] for x in V if pc(x)==s])
    states[6,s]=sorted(map(int,np.unique(arr)))
    for q in states[6,s]:hist[s,q]=(arr==q).sum(axis=1).astype(np.int32)
def outcomes(q0,q1,s,c):
    a,b,u,A,B,U=decode(q0);e,f,v,E,F,V=decode(q1)
    if a*f or A*F:return ()
    # Add the coordinate to the complement. Shattering of the enlarged
    # complement is exact; shattering of X may also arise from the union.
    lo=a; hi=b|f; LO=A|E; HI=F
    mn=u|v
    mx=(A|E)&(b|f)  # empty and full traces on X
    if s<=1:mn=mx
    return tuple(encode(lo,hi,w,LO,HI,U&V) for w in range(mn,mx+1))
pairs={}
for m in range(6,9):
    for j in range(m+2):states[m+1,j]=set()
    for s in range(m+1):
        ps=[]
        for a,b in itertools.product(states[m,s],repeat=2):
            O=outcomes(a,b,s,m-s)
            I=tuple(swap(u) for u in outcomes(swap(a),swap(b),m-s,s))
            if O and I:
                ps.append((a,b,O,I));states[m+1,s].update(O);states[m+1,s+1].update(I)
        pairs[m,s]=ps
    for j in range(m+2):states[m+1,j]=sorted(states[m+1,j])

# Represent complementary roots only once. Root variables give probabilities
# for a uniformly relabeled nine-point H, conditioned on an exact outside
# pattern of popcount k. All rows except integer normalization are homogeneous.
n=0
def new():
    global n
    n+=1;return n-1
roots={}
def root(m,k,s,q):
    if 2*s>m:s,q=m-s,swap(q)
    key=m,k,s,q
    if key not in roots:roots[key]=new()
    return roots[key]
rows=[];rhs=[]
def eq(terms,u=0):
    rows.append(list(terms));rhs.append(u)
def marginal(gs,target):
    for q,terms in gs.items():eq([(j,1) for j in terms]+[(target(q),-1)])
for m in range(6,9):
    for k in range(9-m):
        for s in range(m//2+1):
            # For balanced roots X and complement have identical laws.
            if 2*s==m:
                for q in states[m,s]:
                    if q<swap(q):
                        for kk in (k,k+1):
                            eq([(root(m,kk,s,q),1),(root(m,kk,s,swap(q)),-1)])
            gs=[defaultdict(list) for _ in range(4)]
            for a,b,O,I in pairs[m,s]:
                j=new()
                gs[0][a].append(j);gs[1][b].append(j)
                for pos,opts in ((2,O),(3,I)):
                    if len(opts)==1:gs[pos][opts[0]].append(j)
                    else:
                        ids=[new() for _ in opts]
                        eq([(y,1) for y in ids]+[(j,-1)])
                        for y,q in zip(ids,opts):gs[pos][q].append(y)
            for i,(mm,kk,ss) in enumerate(((m,k,s),(m,k+1,s),(m+1,k,s),(m+1,k,s+1))):
                for q in states[mm,ss]:gs[i][q]
                marginal(gs[i],lambda q:root(mm,kk,ss,q))

# Aggregate equal six-point columns. Their interval objective is identical.
hs=sorted((s,q) for s,q in hist if s<=3)
HH=np.column_stack([size]+[hist[h] for h in hs])
HH=np.unique(HH,axis=0)
scale=new()
base=[]
for k in range(4):
    cols=[new() for _ in HH]
    base.append(cols)
    eq([(j,1) for j in cols]+[(scale,-1)])
    for i,(s,q) in enumerate(hs):
        inds=np.flatnonzero(HH[:,i+1])
        eq([(cols[h],int(HH[h,i+1])) for h in inds]+[(root(6,k,s,q),-C(6,s))])
# Minimize D with b normalized to one. The distribution has mass 'scale'.
eq([(root(9,0,4,q),126) for q in states[9,4]
    if decode(q)[2] and not decode(q)[0] and not decode(q)[4]],1)
c=np.zeros(n,dtype=np.int64)
for s,w in enumerate((252,224,189,144,84)):
    for q in states[9,s]:
        if decode(q)[2]:c[root(9,0,s,q)]+=C(9,s)*w
for k,cols in enumerate(base):
    c[cols]=-252*C(3,k)*HH[:,0]
r=[];cc=[];dd=[]
for j,row in enumerate(rows):
    for i,w in row:r.append(j);cc.append(i);dd.append(w)
M=sparse.coo_matrix((dd,(r,cc)),shape=(len(rows),n),dtype=np.int64).tocsr()
b=np.array(rhs,np.int64)
print("histogram classes",len(HH),"LP shape",M.shape,"nonzeros",M.nnz,
      "setup",round(time.monotonic()-start,1),flush=True)
# Restricted-column solve. Price *all* omitted columns, in integer arithmetic
# when checking the final dual. Start with complete six-point layers.
fixed=np.ones(n,dtype=bool)
for cols in base:fixed[cols]=False
keep=fixed.copy()
for cols in base:
    keep[np.array(cols)[np.flatnonzero(np.isin(HH[:,0],[0,1,6,15,20]))]]=True
for it in range(100):
    rem=276+start-time.monotonic()
    if rem<=1:break
    res=linprog(c[keep],A_eq=M[:,keep],b_eq=b,bounds=(0,None),method="highs-ds",
                options={"time_limit":rem})
    if not res.success:print(res.message,flush=True);break
    y=res.eqlin.marginals
    gap=M.T@y-c
    worst=float(gap.max())
    print(it,"minimum",res.fun,"pricing gap",worst,"columns",keep.sum(),flush=True)
    if worst<1e-6:
        Y=[Fraction(float(x)).limit_denominator(10**6) for x in y]
        den=math.lcm(*(x.denominator for x in Y))
        if den*max([abs(float(x)) for x in Y]+[1])*2000<2**62 and den*max(abs(c))<2**62:
            d=(M.T@np.array([int(x*den) for x in Y],np.int64))-c*den
            print("exact dual max residual",int(d.max()),"denominator",den,
                  "D/b bound",Y[-1] if d.max()<=0 else "not certified",flush=True)
        else:
            d=[Fraction(-int(z)) for z in c]
            for row,yy in zip(rows,Y):
                if yy:
                    for j,w in row:d[j]+=w*yy
            print("exact max residual",max(d),"D/b bound",Y[-1] if max(d)<=0 else "not certified")
        break
    for cols in base:
        ids=np.asarray(cols);ids=ids[gap[ids]>1e-7]
        keep[ids[np.argsort(gap[ids])[-65:]]]=True
```
