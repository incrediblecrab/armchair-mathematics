```python
import itertools as it, json, pathlib, random, tempfile, time
from functools import lru_cache
from collections import Counter
import numpy as np

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8firstlayer_",dir=".")).resolve()
print("audit directory",work,flush=True)

# Test the whole first lattice layer of EACH standard prefix Horn facet.
# Fix delta_r = sum_{i<=r}(lambda_i+mu_i-nu_i) = 1. All other
# deficits and all positive gap magnitudes remain unbounded.
#
# Split weights into top and bottom at r. In the Weyl character formula,
# multiply s_lambda by Dcross=prod_{i<=r<j}(1-x_j/x_i). Its term of
# defect zero is s_{lambda_top} s_{lambda_bot}. There is just one possible
# shuffle at defect one: interchange r and r+1. It contributes only when
# lambda_r=lambda_{r+1}, and is then minus the product in which the last
# top part decreases by 1 and the first bottom part increases by 1.
# For the LR product we multiply the two such numerators and divide by
# Dcross once, then extract the dominant monomial with the two block Weyl
# denominators. The defect-one term of 1/Dcross is sum_{i,j} x_j/x_i.
#
# Therefore c = T*B - z_l*a_l*b_l - z_m*a_m*b_m. T is the top
# coefficient with one tensor factor (standard representation)^*, B
# the bottom coefficient with one extra standard. a_l,b_l are their
# distinguished Pieri summands at the last top and first bottom row;
# z_l is 1 iff the input gap vanishes. Determinant twists are allowed.
#
# Every Pieri summand of T and B is positive for a strictly Horn-feasible
# boundary. For the top, lift a proper block Horn inequality unchanged:
# it has slack >=1 before removing a box from an input or adding to the
# output. For the bottom, prepend [1,r] to all three index sets, shifting
# the local indices by r: the enlarged index partitions are unchanged
# except for zero padding, hence still have c=1. The bottom raw slack is
# >=1-delta_r=0, before adding to an input or removing from the output.
# Trace and saturation then give positivity in each block. This provides
# size-independent integer lower bounds on the number of hives.

def hornrows(n):
    rows=[]
    for r in range(1,n):
        sh={tuple(s[i]-i for i in reversed(range(r))):s for s in it.combinations(range(n),r)}
        for l,I in sh.items():
            for v,K in sh.items():
                if any(a>b for a,b in zip(l,v)): continue
                cells=[(i,j) for i in range(r) for j in range(v[i],l[i],-1)]
                grid=[[0]*(n+2) for _ in range(r)]; u=[0]*r; cnt=Counter()
                def visit(e):
                    if e==len(cells):
                        cnt[tuple(u)]+=1
                        return
                    i,j=cells[e]
                    for q in range(1+(grid[i-1][j] if i else 0),min(i+1,grid[i][j+1] or r)+1):
                        if u[q-1]>=n-r or (q>1 and u[q-2]<=u[q-1]): continue
                        grid[i][j]=q; u[q-1]+=1; visit(e+1); u[q-1]-=1; grid[i][j]=0
                visit(0)
                for m,c in cnt.items():
                    if c==1: rows.append((I,sh[m],K))
    return rows
hr=hornrows(8); hset=set(hr); assert len(hr)==8499
H=np.zeros((len(hr),24),dtype=np.int16)
for k,(i,j,l) in enumerate(hr):
    H[k,list(i)]=1; H[k,[8+a for a in j]]=1; H[k,[16+a for a in l]]=-1
local={k:hornrows(k) for k in range(1,8)}
for r in range(1,8):
    assert set(local[r])<=hset
    def lift(s): return tuple(range(r))+tuple(r+i for i in s)
    assert all((lift(i),lift(j),lift(k)) in hset for i,j,k in local[8-r])

def cost(m):
    return sum(1 for i in range(7) for j in range(i,7) if not m&(((1<<(j-i+1))-1)<<i))
cs=np.array([cost(m) for m in range(128)])
ids=np.arange(128**3,dtype=np.int32)
l,m,n=ids&127,(ids>>7)&127,ids>>14
total=cs[l]+cs[m]+cs[n]
keep=(total<=13)&(np.maximum.reduce([cs[l],cs[m],cs[n]])<=9)
l,m,n,total=[x[keep] for x in (l,m,n,total)]
assert len(l)==638871
pc=np.array([k.bit_count() for k in range(128)],dtype=np.int16)
lbs=[]; stats=[]
for r in range(1,8):
    tt=[1+pc[x&((1<<(r-1))-1)] for x in (l,m,n)]
    bb=[1+pc[x>>r] for x in (l,m,n)]
    t=np.maximum.reduce(tt); b=np.maximum.reduce(bb)
    zl=(l&(1<<(r-1)))==0; zm=(m&(1<<(r-1)))==0
    lb=np.where(~zl&~zm,t*b,0)
    # a_l <= T-(#other top Pieri terms on lambda), b_l similarly.
    # This lower bound is nondecreasing in T and B.
    for z,o,pt,pb in [(zl,zm,tt[0]-1,bb[0]-1),(zm,zl,tt[1]-1,bb[1]-1)]:
        lb=np.where(z&~o,pt*b+pb*t-pt*pb,lb)
    lbs.append(lb)
    bycase=[]
    for k in range(3):
        case=(zl.astype(int)+zm.astype(int))==k
        bycase.append([int(case.sum()),int(np.sum(case&(lb>=4)))])
    stats.append(bycase)
    print("prefix",r,"by number of tied inputs [patterns, certified >=4]",bycase,
          "cost13 covered",int(np.sum((total==13)&(lb>=4))),flush=True)
lb=np.array(lbs)
print("certified (mask, distinguished prefix) pairs",int((lb>=4).sum()),"/",lb.size,
      "patterns certified at all seven possible unit prefixes",int(np.sum(np.min(lb,axis=0)>=4)),flush=True)

# Independent test of the layer identity by exact LR tableau enumeration,
# not sampling a few stretches or treating a lower bound as an equality.
@lru_cache(maxsize=20000)
def lr(L,M,N):
    n=len(L)
    x,y=L[-1],M[-1]
    L=tuple(a-x for a in L); M=tuple(b-y for b in M); N=tuple(c-x-y for c in N)
    if sum(L)+sum(M)!=sum(N) or min(N)<0 or any(a>b for a,b in zip(L,N)): return 0
    if sum(L)<sum(M): L,M=M,L
    if any(a>b for a,b in zip(L,N)): return 0
    cells=[(i,j) for i in range(n) for j in range(N[i],L[i],-1)]
    grid=[[0]*(max(N)+2) for _ in range(n)]; u=[0]*n
    def visit(k):
        if k==len(cells): return 1
        i,j=cells[k]; ans=0
        for q in range(1+(grid[i-1][j] if i else 0),min(i+1,grid[i][j+1] or n)+1):
            if u[q-1]>=M[q-1] or (q>1 and u[q-2]<=u[q-1]): continue
            grid[i][j]=q; u[q-1]+=1; ans+=visit(k+1); u[q-1]-=1; grid[i][j]=0
        return ans
    return visit(0)
def bump(x,i,d): return x[:i]+(x[i]+d,)+x[i+1:]
def variants(x,d):
    return [bump(x,i,d) for i in range(len(x)) if
            (i==0 or x[i]+d<=x[i-1]) and (i+1==len(x) or x[i]+d>=x[i+1])]
def decomposition(B,r):
    l,m,n=B; lt,mt,nt=l[:r],m[:r],n[:r]; lb,mb,nb=l[r:],m[r:],n[r:]
    tv=[[lr(a,mt,nt) for a in variants(lt,-1)],[lr(lt,a,nt) for a in variants(mt,-1)],
        [lr(lt,mt,a) for a in variants(nt,1)]]
    bv=[[lr(a,mb,nb) for a in variants(lb,1)],[lr(lb,a,nb) for a in variants(mb,1)],
        [lr(lb,mb,a) for a in variants(nb,-1)]]
    assert len(set(map(sum,tv)))==len(set(map(sum,bv)))==1
    t,b=sum(tv[0]),sum(bv[0])
    zl=int(lt[-1]==lb[0]); zm=int(mt[-1]==mb[0])
    sub=[z*top[-1]*bot[0] for z,top,bot in zip((zl,zm),tv,bv)]
    return t*b-sum(sub),tv,bv,sub
def partition(mask):
    return tuple(sum((mask>>q)&1 for q in range(j,7)) for j in range(8))
rng=random.Random(81318); counts=Counter(); best={}; checked=0; draws=0
while checked<1200 and draws<400000 and time.monotonic()-start<70:
    draws+=1
    ll,mm=partition(rng.randrange(128)),partition(rng.randrange(128))
    if min(sum(ll),sum(mm))>17: continue
    r=rng.randrange(1,8)
    d=[0]+[rng.choice((1,1,2,2,3)) for _ in range(7)]+[0]; d[r]=1
    nn=tuple(a+b+d[j]-d[j+1] for j,(a,b) in enumerate(zip(ll,mm)))
    if any(a<b for a,b in zip(nn,nn[1:])) or min(nn)<0: continue
    B=(ll,mm,nn)
    calc,tv,bv,sub=decomposition(B,r)
    base=lr(*B)
    assert base==calc,(B,r,base,calc)
    zz=int(ll[r-1]==ll[r])+int(mm[r-1]==mm[r])
    strict=int(np.min(H@np.array(ll+mm+nn)))>=1
    if strict: assert all(min(v)>0 for v in tv+bv)
    mmasks=[sum((x[k]>x[k+1])<<k for k in range(7)) for x in B]
    cc=list(map(cost,mmasks))
    counts[zz,strict]+=1; checked+=1
    if strict and max(cc)<=9 and sum(cc)<=13:
        rec=dict(B=B,r=r,costs=cc,coefficient=base,top_terms=tv,bottom_terms=bv,subtractions=sub)
        if zz not in best or base<best[zz]["coefficient"]: best[zz]=rec
print("independent exact LR identity checks",checked,"by (tied inputs, Horn-strict)",sorted(counts.items()),flush=True)
print("smallest sampled target examples by tied-input case",best,flush=True)
np.savez_compressed(work/"bounds.npz",masks=ids[keep],bounds=lb,H=H)
(work/"audit.json").write_text(json.dumps(dict(prefix_stats=stats,examples=best,checked=checked)))
print("elapsed",round(time.monotonic()-start,2),flush=True)
```
