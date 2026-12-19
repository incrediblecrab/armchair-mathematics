```python
from itertools import product, combinations_with_replacement
from collections import Counter
import time
import numpy as np

# Solve only the 23 residual rank-ten axis shapes. The variables are the
# ten six-trit matrix rows, not independent residues at the 729 profiles.
start = time.monotonic()
R = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
pw = 3**np.arange(5, -1, -1)
Z = (R @ R.T % 3).astype(np.uint8)
neg = (-R % 3) @ pw
plus = ((R[:,None,:] + R[None,:,:]) % 3) @ pw
lines = np.flatnonzero(np.arange(729) < neg)
H = R.sum(1)
types = ((0,0),(1,0),(1,1),(2,0),(2,1),(2,2))
local = []
for a,b in types:
    table = []
    for z in range(3):
        lengths = sorted({x+y for x in range(a+1) for y in range(b+1)
                          if (x-y+z)%3 == 0})
        table.append(None if not lengths else
                     (lengths[0], lengths[-1], int(any(y-x==1 for x,y in zip(lengths,lengths[1:])))))
    local.append(table)

# Summaries of the ways a profile can FAIL: some axis is infeasible;
# sum of minima too large; sum of maxima too small; or even total
# minimum when every axis has step two. Quantification here is existential
# over the allowed residues, separately for each failure mechanism.
env = np.zeros((6,8,6), dtype=np.int16)
for j in range(6):
    for m in range(1,8):
        opts = [local[j][z] for z in range(3) if m>>z & 1]
        ok = [s for s in opts if s is not None]
        par = {l%2 for l,u,p in ok if not p}
        env[j,m] = (int(None in opts), max((s[0] for s in ok), default=-100),
                    min((s[1] for s in ok), default=100), int(not par),
                    int(len(par)==2), int(par=={1}))

def failure(t):
    e,l,u,no,both,o = t.T
    return (e>0) | (l+H>21) | (u+H<21) | ((no==0)&((both>0)|((o+H)%2==0)))

def summaries(js, ds):
    out,cache = [],{}
    for j,D in zip(js,ds):
        key=(j,D.tobytes())
        if key not in cache:
            z=Z[D]
            if len(D)==729:
                m=np.full(729,7); m[0]=1
            elif len(D)==1:
                m=1<<z[0]
            else:
                m=np.bitwise_or.reduce(1<<z,axis=0)
            cache[key]=env[j,m]
        out.append(cache[key])
    return out

def propagate(js,ds,valid):
    while True:
        E=summaries(js,ds)
        T=sum(E)
        if np.any(valid & ~failure(T)): return None
        new=[]
        cache={}
        for i,(j,D) in enumerate(zip(js,ds)):
            key=j,D.tobytes()
            if key not in cache:
                keep=np.ones(len(D),dtype=bool)
                for z in range(3):
                    banned=valid & ~failure(T-E[i]+env[j,1<<z])
                    if banned.any():
                        keep &= ~(Z[np.ix_(D,np.flatnonzero(banned))]==z).any(1)
                cache[key]=D[keep]
            new.append(cache[key])
            if not len(new[-1]): return None
        if all(len(x)==len(y) for x,y in zip(ds,new)): return ds,E
        ds=new

def kernel(js,ds,E,valid,I):
    # The rows in I have a common kernel of size >= 3^(6-|I|).
    # At h, h+d, h-d their residue tuple must be identical for kernel d;
    # at the opposite profiles the tuple is negated. Test the entire affine
    # line, allowing all OTHER rows to behave independently at each point.
    p=len(I)
    tuples=np.array(list(product(range(3),repeat=p)),dtype=np.int16)
    n=len(tuples)
    nt=(-tuples%3) @ (3**np.arange(p-1,-1,-1))
    other=sum((E[i] for i in range(len(js)) if i not in I),
              np.zeros((729,6),dtype=np.int16))
    possible=np.ones((n,729),dtype=bool)
    stats=np.zeros((n,6),dtype=np.int16)
    for k,i in enumerate(I):
        stats+=env[js[i],1<<tuples[:,k]]
        if len(ds[i])<729:
            z=Z[ds[i]]
            for a in range(3):
                possible[tuples[:,k]==a] &= (z==a).any(0)
    possible[1:,0]=False
    cache={}
    for s,st in enumerate(stats):
        key=st.tobytes()
        if key not in cache: cache[key]=~valid | failure(other+st)
        possible[s] &= cache[key]
    possible &= possible[np.ix_(nt,neg)]
    bits=[int.from_bytes(b.tobytes(),'little') for b in
          np.packbits(possible.T,axis=1,bitorder='little')]
    if not all(bits): return []
    # Test the most restrictive profiles first, one representative suffices
    # for rejecting a candidate direction.
    order=sorted(range(729),key=lambda i:bits[i].bit_count())
    good=[]
    for d in lines:
        hi,lo=plus[d],plus[neg[d]]
        if all(bits[h]&bits[hi[h]]&bits[lo[h]] for h in order):
            good.append(d)
    return good

def shapes(d):
    for sh in combinations_with_replacement(range(6),10):
        if sum(4-sum(types[i]) for i in sh)!=d: continue
        a,b,c,x,y,z=(sh.count(i) for i in range(6))
        if d==9 and (a,b,c)==(0,0,0) and x in (2,3,4): yield sh
        if d==10 and (a,b,c)==(0,0,0) and x>=1: yield sh
        if d==11 and ((a,b,c)==(0,0,0) and x>=1 or
                      (a,b,c) in ((0,0,1),(0,1,0))): yield sh

def solve(js,c):
    valid=(R<=c).all(1)
    counts=Counter()
    allD=np.arange(729,dtype=np.int16)
    def rec(ds,depth,root):
        if time.monotonic()-start>275: raise TimeoutError
        counts['nodes']+=1
        z=propagate(js,ds,valid)
        if z is None:
            counts['arc']+=1
            return True
        ds,E=z
        if root: counts['root_domains']=tuple(len(x) for x in ds)
        if all(len(x)==1 for x in ds):
            rows=[int(x[0]) for x in ds]
            # Completely independent final check, using length bitsets.
            for hh in np.flatnonzero(valid):
                bits=1<<int(H[hh])
                for j,u in zip(js,rows):
                    a,b=types[j]
                    ls={x+y for x in range(a+1) for y in range(b+1)
                        if (x-y+int(Z[u,hh]))%3==0}
                    new=0
                    for l in ls: new|=bits<<l
                    bits=new
                assert not(bits>>21&1)
            print("COUNTEREXAMPLE types",js,"c",c.tolist(),"row codes",rows,flush=True)
            raise SystemExit
        free=sorted((i for i in range(10) if len(ds[i])>1),
                    key=lambda i:(len(ds[i]), js[i]==3,js[i]!=1),reverse=True)
        choices=[tuple(free[:5])]
        pure=tuple(i for i in free if js[i]==3)[:5]
        if pure and pure!=choices[0]: choices.append(pure)
        branch=None
        for I in choices:
            dirs=kernel(js,ds,E,valid,I)
            need=(3**(6-len(I))-1)//2
            if len(dirs)<need:
                counts['kernel']+=1
                return True
            if len(dirs)<=8 and len(dirs)==need:
                # The entire nonzero common kernel is now known.
                nd=list(ds)
                for i in I:
                    nd[i]=ds[i][(Z[np.ix_(ds[i],dirs)]==0).all(1)]
                if any(not len(x) for x in nd):
                    counts['kernel']+=1
                    return True
                if any(len(x)<len(y) for x,y in zip(nd,ds)):
                    return rec(nd,depth,False)
            if len(dirs)<=8 and any(len(ds[i])>10 for i in I):
                branch=(I,dirs)
        if depth>=3 or counts['nodes']>350: return False
        small=min(free,key=lambda i:len(ds[i]))
        if len(ds[small])<=9:
            for v in ds[small]:
                nd=list(ds); nd[small]=np.array([v])
                if not rec(nd,depth+1,False): return False
            return True
        if branch is not None:
            I,dirs=branch
            for d in dirs:
                nd=list(ds)
                for i in I: nd[i]=ds[i][Z[ds[i],d]==0]
                if all(len(x) for x in nd) and not rec(nd,depth+1,False):
                    return False
            return True
        if not root: return False
        # The first pinned row is taken up to permutations of correction
        # columns with equal multiplicity. Later splits use no such symmetry.
        i=next((i for i in free if js[i] in (1,2)),free[0])
        reps=[v for v in ds[i] if all(c[j]!=c[j+1] or R[v,j]<=R[v,j+1]
                                       for j in range(5))]
        for v in reps:
            nd=list(ds); nd[i]=np.array([v])
            if not rec(nd,depth+1,False): return False
        return True
    result=rec([allD]*10,0,True)
    return result,counts

for d in (9,10,11):
    for c in sorted(t for t in combinations_with_replacement(range(3),6) if sum(t)==d+1):
        for js in shapes(d):
            try:
                solved,ctr=solve(js,np.array(c))
            except TimeoutError:
                print("TIME LIMIT at",d,c,js,flush=True)
                raise SystemExit
            print("d",d,"c",''.join(map(str,c)),"axis-type counts",
                  ''.join(str(js.count(i)) for i in range(6)),
                  "EXCLUDED" if solved else "open",
                  dict(ctr),"sec",round(time.monotonic()-start,1),flush=True)
```
