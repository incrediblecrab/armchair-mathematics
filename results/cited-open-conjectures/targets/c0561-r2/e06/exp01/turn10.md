```python
from itertools import permutations, combinations, combinations_with_replacement
from functools import lru_cache
import time
import numpy as np

# Find the least monotone shattering cost forced by the 16 witnesses of
# an exceptional S. This prices the SAME unrestricted roots without
# assuming that the witnesses respect any coordinate symmetry.
start = time.monotonic()
S = 15
fns = np.arange(65536, dtype=np.int32)
w = (252,224,189,144,42)
def subs(x):
    y = x
    while True:
        yield y
        if not y: break
        y = (y-1)&x

# sh[A] describes all probes shattered by the subfamily A of the 16 rows.
sh = np.zeros(65536,dtype=np.uint16)
for s in range(16):
    yes = np.ones(65536,dtype=bool)
    for t in subs(s):
        yes &= (fns & sum(1<<r for r in range(16) if r&s==t)) != 0
    sh |= yes.astype(np.uint16)<<s
price = np.zeros((5,65536),dtype=np.int16)
for d in range(5):
    for s in range(16):
        k = d+s.bit_count()
        if k<=4:
            price[d] += (((fns>>s)&1)*w[k]).astype(np.int16)
base = int(price[0,sh[65535]])
unary = price[1,sh[fns]&sh[65535^fns]].astype(np.int32)
chains = []
perms = []
for pi in permutations(range(4)):
    c=[0]
    for j in pi: c.append(c[-1]|1<<j)
    chains.append(c)
    perms.append([sum(((x>>j)&1)<<pi[j] for j in range(4)) for x in range(16)])
words=np.zeros((24,65536),dtype=np.uint8)
for i,c in enumerate(chains):
    for j,r in enumerate(c):
        words[i] |= (((fns>>r)&1)<<j).astype(np.uint8)

# Exact integer prices from turn 6. Compute the best possible *remaining*
# chain slack conditional on every prefix of up to five selected columns.
P=np.array([0,252,1008,1008,1008,1071,1008,1008,252,315,1071,1071,252,315,252,252,
            0,252,1008,1008,1008,1071,1008,1008,0,252,1008,1008,0,252,0,0],dtype=np.int32)
unit=24*unary-P[words].sum(axis=0,dtype=np.int32)
umin=int(unit.min())
unit-=umin
C=np.array(list(combinations_with_replacement(range(32),5)),dtype=np.int16)
ok=((C&1)==0).any(1)&((C&16)!=0).any(1)
for u,v in combinations(range(5),2):
    ok &= (((C>>u)&1) & (1^((C>>v)&1))).any(1)
C=C[ok]
u=np.arange(32,dtype=np.int16)
x,y=u[:,None],u[None,:]
joint=(189*((x&y!=0)&(x&(31^y)!=0)&((31^x)&y!=0)&((x|y)!=31))).astype(np.int16)
chaincost=P[C].sum(1,dtype=np.int32)
for i,j in combinations(range(5),2): chaincost+=joint[C[:,i],C[:,j]]
cmin=int(chaincost.min())
base24=24*(base+cmin)+5*umin
assert base24==24*5280
table=[None]*6
table[5]=np.full(32**5,30000,dtype=np.int16)
for pi in permutations(range(5)):
    ix=C[:,pi[0]].astype(np.int32)
    for j in pi[1:]: ix=(ix<<5)|C[:,j]
    table[5][ix]=chaincost-cmin
for k in range(4,-1,-1):
    table[k]=table[k+1].reshape(-1,32).min(axis=1)
assert table[0][0]==0

# Clauses: every forward inclusion of core rows must be broken by an
# outside column, row 0 is not all ones, and row 15 is not all zeros.
clauses=[(r,s) for r in range(16) for s in range(16) if r!=s and r&s==r]
cb=[(((fns>>r)&1)!=0)&(((fns>>s)&1)==0) for r,s in clauses]
cb += [((fns&1)==0),((fns>>15)!=0)]
cb=np.array(cb,dtype=bool)
rootcl=clauses.index((0,15))
rep=np.ones(65536,dtype=bool)
for p in perms:
    fp=np.zeros(65536,dtype=np.int32)
    for j,z in enumerate(p):
        fp |= ((fns>>j)&1)<<z
    rep &= fns<=fp
print("conditional chain tables, exact dual floor:",[len(t) for t in table],base24//24,flush=True)

def direct(cols):
    cols=tuple(cols)+(0,)*(5-len(cols))
    B=[r|(sum(((f>>r)&1)<<i for i,f in enumerate(cols))<<4) for r in range(16)]
    assert not any(x!=y and x&y==x for x in B for y in B)
    assert 15 not in B and 496 not in B
    H=[s for s in range(512) if len({s&x for x in B})==1<<s.bit_count()]
    h=[sum(s.bit_count()==k for s in H) for k in range(5)]
    t=sum(s.bit_count()==4 and s not in B and (511^s) not in B for s in H)
    return sum(a*b for a,b in zip(w,h)),B,h,t

def pair_correction(f,ids):
    v=sh[f&ids]&sh[f&(65535^ids)]&sh[(65535^f)&ids]&sh[65535^(f|ids)]
    # Only outside pairs actually shattered ON the chain were charged
    # by its chaincost; refund the difference from their true full cost.
    mc=joint[words[:,f,None],words[:,ids]].sum(0,dtype=np.int32)
    ans=24*price[2,v].astype(np.int32)-mc
    assert (ans>=0).all()
    return ans

class Found(Exception): pass
class Deadline(Exception): pass

def decide(cap,until):
    nodes=0
    certificate=None
    def dfs(X,ids,unc,prefix,spent,extra):
        # spent = exact selected unary residuals and pair corrections.
        # extra[g] = residual unary cost of g plus its pair corrections
        # against X. Higher-order shattering terms are nonnegative.
        nonlocal nodes,certificate
        nodes+=1
        if nodes%32==1 and time.monotonic()>until: raise Deadline
        if not len(unc):
            score,B,h,t=direct(X)
            if score<=cap:
                certificate=(score,B,h,t)
                raise Found
            # Padding with constant columns cannot increase score; adding
            # other columns cannot decrease it, so no extension is needed.
            return
        d=len(X)
        if d==5 or not len(ids): return
        room=24*cap-base24-spent
        good=extra<=room
        ids,extra=ids[good],extra[good]
        if not len(ids): return
        ds=table[d+1][(prefix[:,None]<<5)|words[:,ids]]
        good=(ds.max(0)<30000)&(ds.sum(0,dtype=np.int32)+extra<=room)
        ids,extra=ids[good],extra[good]
        if not len(ids): return
        if d==0:
            cl=rootcl
        else:
            cts=cb[np.ix_(unc,ids)].sum(1)
            if not cts.min(): return
            cl=unc[cts.argmin()]
        pick=np.flatnonzero(cb[cl,ids] & (rep[ids] if d==0 else True))
        # At the root we may permute S to canonicalize the first column
        # breaking 0 -> 15. Do not canonicalize any subsequent column.
        live=np.ones(len(ids),dtype=bool)
        for j in pick:
            f=int(ids[j])
            live[j]=False
            nc=unc[~cb[unc,f]]
            if d==4 and len(nc): continue
            if len(nc):
                nxt=ids[live]
                ne=extra[live]+pair_correction(f,nxt)
            else:
                nxt,ne=ids[:0],extra[:0]
            dfs(X+(f,),nxt,nc,(prefix<<5)|words[:,f],
                spent+int(extra[j]),ne)
    ids=fns[unit<=24*cap-base24]
    try:
        dfs((),ids,np.arange(len(cb)),np.zeros(24,dtype=np.int32),0,unit[ids])
    except Found:
        return "SAT",nodes,certificate
    except Deadline:
        return "UNKNOWN",nodes,None
    return "EXHAUSTED",nodes,None

# Feasibility at cap proves nothing about negative credit: this is only
# a bound on the positive part of the score. Exhaustion certifies that a
# failure must have 252|B| > cap (indeed, strictly above the true minimum).
end=start+265
safe=5280
for cap in (5292,5544,5796,6048,6300,6552,6804,7056,7308):
    status,n,cert=decide(cap,end)
    print("witness cost cap,decision,branch nodes:",cap,status,n,flush=True)
    if status=="EXHAUSTED":
        safe=cap+1
    else:
        if cert: print("witness-cost model (not a credit violation):",cert,flush=True)
        break
print("all unrestricted roots: exact monotone cost >=",safe,
      "so negative credit requires size >=",safe//252+1,flush=True)
```
