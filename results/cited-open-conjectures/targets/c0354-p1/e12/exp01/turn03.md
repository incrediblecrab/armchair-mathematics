```python
from math import comb, prod
from functools import cache
from pathlib import Path
from itertools import product
from fractions import Fraction
import tempfile, json, gzip, time, sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="multitrade17-", dir=".")).resolve()
print("certificates:", out, flush=True)

@cache
def L(m,r):
    return sum(comb(m,h) for h in range(r+1))

def K(m,t):
    r,e = divmod(m-t,2)
    return (1 << e)*L(t+2*r,r)

def splits(p,q):
    return [K(m,p)*K(p+q+17-m,q) for m in range(p,p+18)]

def Bs(p,q):
    return [2*L(p+2*r,r)*L(q+16-2*r,8-r) for r in range(9)]

# With top T(r,0), all members have <=r holes in X, |X|=m=p+2r,
# and <=t+1 hits in Y, |Y|=v=q+2t+1. Thus only the (t+1)-hit
# layer can violate q-union; a violation there is simultaneous
# disjointness of holes and hits. In a fixed h-hole layer the conflict
# graph is KG(m,h) x KG(v,t+1). Its independence ratio is at most
# max(h/m,(t+1)/v): the normalized Kneser disjointness operator has
# eigenvalues (-1)^i (h)_i/(m-h)_i; apply Hoffman to its tensor product.
# For h=0 the first operator is [1]. Reverse-complement for T(r,1).
@cache
def head(m,r):
    return tuple((comb(m,h),comb(m-1,h-1) if h else 0) for h in range(r+1))

def one_top(p,q,r):
    t = 8-r
    m,v = p+2*r,q+2*t+1
    k = t+1
    cy,sy = comb(v,k),comb(v-1,k-1)
    return L(m,r)*L(v,t)+sum(max(x*sy,s*cy) for x,s in head(m,r))

B = max(splits(4,4))
U = one_top(4,4,4)
print("priority one-top bound in either orientation:",U,"benchmark:",B,
      "unavoidable loss with precisely one top:",end=" ")
# At equality the h=0 slice is maximum intersecting on 5-subsets of
# 13: EKR uniqueness makes it a star. Every other h slice must use
# that very star, by cross-intersection with h=0. Left shifting puts
# its center first in Y. Thus equality requires BOTH product tops.
# Deleting either top removes exactly one set.
assert U == B and 13 > 2*5 and comb(4,4)**2 == 1
print(1,"attained cardinality:",B-1,flush=True)

sieves = sorted(Path(".").glob("trade17-*/sieve.json.gz"))
if sieves:
    with gzip.open(sieves[-1],"rt") as f:
        sv = json.load(f)
    to_check = [(p,q) for q,spans in enumerate(sv["unresolved_by_q_starting_at_2"],2)
                for lo,hi in spans for p in range(lo,hi+1)]
else:
    # Useful stand-alone run even if preceding runs' files are ephemeral.
    to_check = [(p,q) for q in range(2,161) for p in range(2,q+1)]
nt = npairs = 0
bad = []
for p,q in to_check:
    b = max(Bs(p,q))
    local = []
    for r in range(max(0,8-q),min(8,p)+1):
        for e,u in enumerate((one_top(p,q,r),one_top(q,p,8-r))):
            nt += 1
            if u>b:
                local.append([r,e,u-b])
    if local:
        bad.append([p,q,local])
    else:
        npairs += 1
with gzip.open(out/"single-top-residual.json.gz","wt") as f:
    json.dump(bad,f)
print("one-top sieve: parameter pairs, feasible top branches, all branches cleared,"
      " unresolved pairs, unresolved branches:",len(to_check),nt,npairs,len(bad),
      sum(len(row[2]) for row in bad),"first residuals:",bad[:3],flush=True)

# Exact joint closure over all outsiders supplied by BOTH flanking
# products. Unlike two separate flows, this charges shared deletions once.
# Cells record ranks on common permutation blocks of all three products.
# Two cells have a conflict edge iff there is at least one conflicting
# pair of actual sets. The largest optimal closure is group invariant,
# even though a feasible family need not be group invariant.
def joint(p,q,r):
    n = p+q+17
    suppliers = sorted(set((r,max(r-1,0),min(r+1,8))))
    cuts = sorted({0,n}|{p+2*h+i for h in suppliers for i in (0,1)})
    m = np.diff(cuts).astype(np.int16)
    cells = np.array(list(product(*(range(int(z)+1) for z in m))),np.int16)
    f = np.column_stack((np.zeros(len(cells),np.int16),cells.cumsum(axis=1)))
    def membership(h):
        j = cuts.index(p+2*h)
        return (f[:,j]>=p+h)&(f[:,-1]-f[:,j+1]<=8-h)
    P = membership(r)
    O = np.logical_or.reduce([membership(h) for h in suppliers]) & ~P
    od,pd = cells[O],cells[P]
    def weights(x):
        return np.fromiter((prod(comb(int(z),int(k)) for z,k in zip(m,t))
                            for t in x),np.int64,len(x))
    wo,wp = weights(od),weights(pd)
    bench = splits(p,q)
    assert sum(map(int,wp)) == max(bench)
    def conflict(x,Y):
        s = x+Y
        return ((np.maximum(s-m,0).sum(axis=1)<p)|
                (np.maximum(m-s,0).sum(axis=1)<q))
    I,J = len(od),len(pd)
    src,sink = I+J,I+J+1
    inf = int(wo.sum())+1
    assert max(inf,int(wp.max())) < 2**31
    uu = [np.full(I,src,np.int32),I+np.arange(J,dtype=np.int32)]
    vv = [np.arange(I,dtype=np.int32),np.full(J,sink,np.int32)]
    cc = [wo,wp]
    for i,x in enumerate(od):
        js = np.flatnonzero(conflict(x,pd)).astype(np.int32)
        uu.append(np.full(len(js),i,np.int32))
        vv.append(I+js)
        cc.append(np.full(len(js),inf,np.int64))
    G = csr_matrix((np.concatenate(cc),(np.concatenate(uu),np.concatenate(vv))),
                   shape=(sink+1,sink+1))
    ff = maximum_flow(G,src,sink)
    F = ff.flow.tocsr()
    R = G-F
    R.eliminate_zeros()
    srcside = np.zeros(sink+1,bool)
    srcside[breadth_first_order(R,src,return_predecessors=False)] = True
    D = np.zeros(J,bool)
    added = od[srcside[:I]]
    for x in added:
        D |= conflict(x,pd)
    gain = int(wo[srcside[:I]].sum()-wp[D].sum())
    val = int(ff.flow_value)
    assert gain == int(wo.sum())-val and val == int(G[srcside][:,~srcside].sum())
    F = F.tocoo()
    e = (F.row<I)&(F.col>=I)&(F.col<I+J)&(F.data>0)
    u,v,w = F.row[e],F.col[e]-I,F.data[e].astype(np.int64)
    su,sv = np.zeros(I,np.int64),np.zeros(J,np.int64)
    np.add.at(su,u,w); np.add.at(sv,v,w)
    assert (su<=wo).all() and (sv<=wp).all() and int(w.sum())==val
    np.savez_compressed(out/f"joint-{p}-{q}-{r}.npz",p=p,q=q,r=r,suppliers=suppliers,
                        cuts=cuts,outside=od,product=pd,flow_u=u,flow_v=v,flow_w=w,
                        chosen=srcside[:I],deleted=D,split_counts=bench)
    print("both flanks at once: (n,p,q), r, cells outside/inside, outside weight,"
          " certified flow, relaxed gain:",(n,p,q),r,(I,J),int(wo.sum()),val,gain,flush=True)
    if gain>0:
        family = np.vstack((added,pd[~D]))
        for i,x in enumerate(family):
            j = np.flatnonzero(conflict(x,family[i:]))
            if len(j):
                print("not a witness: incompatible optimizer cells",x.tolist(),
                      family[i+int(j[0])].tolist(),flush=True)
                break
        else:
            actual = sum(map(int,weights(family)))
            assert actual == max(bench)+gain > max(bench)
            print("VERIFIED WIN",p,q,cuts,family.tolist(),actual,bench,flush=True)

near = []
for q in range(2,13):
    for p in range(2,q+1):
        bs = Bs(p,q)
        h,t = sorted(range(9),key=lambda j:-bs[j])[:2]
        if 0<h<8:
            near.append((Fraction(bs[h]-bs[t],bs[h]),p,q,h))
joint(4,4,4)
for _,p,q,h in sorted(near)[:8]:
    if (p,q)!=(4,4):
        joint(p,q,h)

engines = sorted(Path(".").glob("closure17-*/closure.py"))
if engines:
    sys.path.insert(0,str(engines[-1].resolve().parent))
    from closure import Engine, pref, pc, full
    E = Engine(4,4,4)
    # Precisely-one-top and two-top are already bounded. Process the
    # zero-top problem, first allowing all nine splitting radii as
    # suppliers in increasing windows, finally allowing arbitrary types.
    baseallow = E.a+E.b < 8
    Ps = [(pref[2*h,E.s]>=E.a+h)&(pc[E.s]-pref[2*h+1,E.s]+E.b<=8-h)
          for h in range(9)]
    jobs = []
    for radius in (1,2,3,4):
        eligible = np.logical_or.reduce(Ps[4-radius:5+radius]) & baseallow
        jobs.append((f"window{radius}",eligible))
    jobs.append(("unrestricted",baseallow))
    tree = {}
    def store():
        with open(out/"tree.json","w") as f:
            json.dump(tree,f)
    for name,initial in jobs:
        tree[name] = {}
        frontier = [((),initial)]
        # Keep a time reserve for the unrestricted root. Every unprocessed
        # node is recorded, never silently counted as a certificate.
        budget = 32 if name!="unrestricted" else 260
        until = min(start+275,time.monotonic()+budget)
        leaves = 0
        while frontier and time.monotonic()<until:
            path,allow = frontier.pop()
            label = name+"-"+"".join(map(str,path))
            ub,fam = E.solve(allow,out,label,symmetric=not path)
            key = "".join(map(str,path))
            tree[name][key] = dict(bound=ub)
            if ub<=E.B:
                leaves += 1
                continue
            sp = E.split(fam,allow)
            if sp is None:
                # Independently enumerate the prefix conflicts of EVERY
                # selected vertex via the exact integer dominance transform.
                ix = np.flatnonzero(fam)
                for side,(A,T) in enumerate(E.orient):
                    Z = E.mass(fam,side)
                    for av in np.unique(A[ix]):
                        sub = ix[A[ix]==av]
                        assert not E.sector_mass(Z,int(av)-1,full^T[sub]).any()
                actual = sum(comb(4,int(E.a[i]))*comb(4,int(E.b[i])) for i in ix)
                assert actual == ub > max(splits(4,4))
                np.savez_compressed(out/(label+"-prefix-verified.npz"),
                                    a=E.a[ix],s=E.s[ix],b=E.b[ix])
                print("prefix-verified positive family; retained for direct definition replay:",
                      len(ix),actual,flush=True)
                break
            rule,children = sp
            tree[name][key]["rule"] = list(map(int,rule))
            for j in (1,0):
                frontier.append((path+(j,),children[j]))
        pending = ["".join(map(str,path)) for path,_ in frontier]
        tree[name]["pending"] = pending
        store()
        print("search status:",name,"flow nodes:",len(tree[name])-1,
              "closed leaves:",leaves,"pending nodes:",len(pending),flush=True)
else:
    print("Prior closure generator unavailable in this run; no unrestricted branch claimed.",
          flush=True)
```
