```python
from math import comb
from fractions import Fraction
from pathlib import Path
from functools import cache
import base64, gzip, hashlib, json, tempfile, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-all-suppliers17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def K(m,t):
    r,e = divmod(m-t,2)
    return (1 << e)*sum(comb(m-e,i) for i in range(r+1))

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def run(p,q,r,h,seconds):
    # No supplier restriction: admit every self-passing outside type, not
    # only types occurring in another product. The controlled restriction
    # is invariance on the first m and last v coordinates. Enlarging h by
    # two removes one coordinate from each symmetry block.
    tic = time.monotonic()
    stop = min(start+278,tic+seconds)
    n = p+q+17
    g = (h-1)//2
    m,v = p+2*r-g,q+16-2*r-g
    assert min(m,v,g)>=0 and m+h+v==n
    bench = [K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B = max(bench)
    S = np.arange(1<<h,dtype=np.int16)
    H = np.array([[(int(s)&((1<<j)-1)).bit_count() for s in S]
                  for j in range(h+1)],np.int16)
    k = H[-1]
    meet = np.maximum.reduce([H[j,:,None]+H[j,None,:]-j for j in range(h+1)])
    zero = h-k[:,None]-k[None,:]+meet
    # Independent exhaustive check of the prefix formula on all middle
    # words. Shift either member to the left without changing its rank.
    dom = np.all(H[:,:,None]>=H[:,None,:],axis=0)&(k[:,None]==k[None,:])
    assert np.array_equal(meet,np.array([
        [min((int(s)&int(t)).bit_count() for t in S[dom[:,u]])
         for u in S] for s in S]))
    types = []
    for a in range(m+1):            # holes on first block
        for b in range(v+1):        # ones on last block
            o = max(0,m-2*a)+max(0,2*b-v)
            z = max(0,2*a-m)+max(0,v-2*b)
            for s in S[(o+meet.diagonal()>=p)&(z+zero.diagonal()>=q)]:
                types.append((a,int(s),b))
    a,s,b = np.array(types,np.int16).T
    P = (a+g-H[g,s]<=r)&(b+k[s]-H[g+1,s]<=8-r)
    W = np.array([comb(m,i)*comb(v,j) for i,t,j in types],np.int64)
    assert int(W[P].sum())==B
    N = len(W)
    print("case",(n,p,q),"free middle width",h,"blocks",(m,h,v),
          "self-passing product/outside cells",int(P.sum()),int((~P).sum()),flush=True)
    if N>7900:
        print("not run: matrix-size limit",flush=True)
        return
    bad = np.empty((N,N),bool)
    for i,(A,T,D) in enumerate(types):
        bad[i] = ((np.maximum(0,m-A-a)+np.maximum(0,D+b-v)+meet[T,s]<p) |
                  (np.maximum(0,A+a-m)+np.maximum(0,v-D-b)+zero[T,s]<q))
    assert not bad.diagonal().any() and not bad[np.ix_(P,P)].any()
    assert np.array_equal(bad,bad.T)
    nb = [bitset(row) for row in bad]
    V = (1<<N)-1
    pm = bitset(P)
    weight = list(map(int,W))
    def mass(mask):
        return sum(weight[i] for i in bits(mask))
    def vertex_array(mask):
        return np.fromiter(bits(mask),np.int32,mask.bit_count())

    # If N_bad(i) is contained in N_bad(j), every globally maximal
    # compatible support containing j also contains i. Only compute
    # columns of this implication relation when a branch needs them.
    degree = bad.sum(axis=1)
    @cache
    def forces(i):
        x = nb[i]
        eligible = np.flatnonzero((degree>=degree[i])&~bad[i])
        return sum(1<<int(j) for j in eligible if x & ~nb[j] == 0)

    def cut(mask):
        I,J = vertex_array(mask & ~pm),vertex_array(mask & pm)
        U,T = len(I),len(J)
        u,vv = np.nonzero(bad[np.ix_(I,J)])
        source,sink = U+T,U+T+1
        total,base = int(W[I].sum()),int(W[J].sum())
        # Any capacity greater than the smaller shore weight suffices.
        inf = min(base,total)+1
        assert max(inf,int(W.max()))<2**31
        G = csr_matrix((np.r_[W[I],W[J],np.full(len(u),inf,np.int64)],
                        (np.r_[np.full(U,source),U+np.arange(T),u],
                         np.r_[np.arange(U),np.full(T,sink),U+vv])),
                       shape=(sink+1,sink+1))
        ff = maximum_flow(G,source,sink)
        R = G-ff.flow
        R.eliminate_zeros()
        reach = np.zeros(sink+1,bool)
        reach[breadth_first_order(R,source,return_predecessors=False)] = True
        ins = I[reach[:U]]
        dmask = np.any(bad[np.ix_(ins,J)],axis=0)
        fam = np.r_[ins,J[~dmask]]
        ub = base+total-int(ff.flow_value)
        assert int(W[fam].sum())==ub
        fc = ff.flow.tocoo()
        ix = (fc.row<U)&(fc.col>=U)&(fc.col<U+T)&(fc.data>0)
        transfers = [(int(I[i]),int(J[j]),int(w))
                     for i,j,w in zip(fc.row[ix],fc.col[ix]-U,fc.data[ix])]
        return ub,fam,transfers

    def class_cover(mask,flow,iters):
        # A product cell can pay simultaneously for an entire group of
        # mutually incompatible outside cells. Construct integer-audited
        # covers with a restricted master LP; never prune on its objective.
        I,J = vertex_array(mask & ~pm),vertex_array(mask & pm)
        U,T = len(I),len(J)
        loc = {int(i):u for u,i in enumerate(I)}
        jp = {int(j):v for v,j in enumerate(J)}
        col = set((jp[j],(loc[i],)) for i,j,w in flow)
        near = [np.flatnonzero(bad[I,j]) for j in J]
        bO = bad[np.ix_(I,I)]
        deg = bO.sum(axis=1)
        rng = np.random.default_rng(815)
        best = None
        for it in range(iters):
            if time.monotonic()>=stop or not len(col):
                break
            cs = sorted(col)
            rr,cc,dd = [],[],[]
            for f,(v0,G) in enumerate(cs):
                rr.append(v0); cc.append(f); dd.append(1)
                for u0 in G:
                    rr.append(T+u0); cc.append(f); dd.append(-1)
            z = len(cs)
            A = coo_matrix((np.r_[dd,-np.ones(U)],
                            (np.r_[rr,T+np.arange(U)],np.r_[cc,z+np.arange(U)])),
                           shape=(T+U,z+U)).tocsr()
            res = linprog(np.r_[np.zeros(z),np.ones(U)],A_ub=A,
                          b_ub=np.r_[W[J],-W[I]],bounds=(0,None),method="highs")
            if not res.success:
                break
            scale = 1<<24
            free = [int(x)*scale for x in W[J]]
            rem = [int(x)*scale for x in W[I]]
            cert = []
            for f in np.flatnonzero(res.x[:z]>1e-10):
                j,G = cs[f]
                y = min(free[j],round(scale*float(res.x[f])))
                if not y:
                    continue
                free[j] -= y
                term = [int(J[j])]+[int(I[u]) for u in G]
                for u in G:
                    rem[u] -= y
                cert.append([y,term])
            roof = int(W[J].sum())+sum(max(0,x) for x in rem)//scale
            if best is None or roof<best[0]:
                best = (roof,cert)
            if roof<=B:
                break
            price = np.maximum(0,-res.ineqlin.marginals[:T])
            profit = np.maximum(0,-res.ineqlin.marginals[T:])
            count = len(col)
            for order in (profit+1e-8*deg/(1+deg.max()),
                          profit*(1+0.12*rng.random(U)),
                          profit*(1+0.25*rng.random(U))):
                for j,adj in enumerate(near):
                    av = adj[profit[adj]>1e-9]
                    if not len(av):
                        continue
                    av = av[np.argsort(-order[av],kind="stable")]
                    G = []
                    while len(av):
                        u = int(av[0]); G.append(u)
                        av = av[bO[u,av]]
                    if sum(profit[G])>price[j]+1e-8:
                        col.add((j,tuple(sorted(G))))
            if len(col)==count:
                break
        return best

    nodes = []
    stack = [("",V)]
    stats = dict(cut=0,cover=0,split=0)
    root = None
    won = False
    while stack and time.monotonic()<stop:
        path,M = stack.pop()
        ub,fam,flow = cut(M)
        if root is None:
            root = ub
            print("all-outsider max-closure gain before internal conflicts:",ub-B,
                  "optimizer conflicting pairs",int(bad[np.ix_(fam,fam)].sum()//2),
                  flush=True)
        if ub<=B:
            nodes.append([path,"cut",flow]); stats["cut"]+=1
            continue
        if not len(path) or (N<=2200 and len(path)<=5):
            cover = class_cover(M,flow,28 if not path else 6)
            if cover is not None:
                if not path:
                    print("root audited price-class gain bound:",cover[0]-B,flush=True)
                if cover[0]<=B:
                    nodes.append([path,"cover",cover[1]]); stats["cover"]+=1
                    continue
        fm = sum(1<<int(i) for i in fam)
        # A pivot either forces all conflicting optimizer cells out or,
        # when absent, forces every cell requiring it out. Select for
        # balance. This covers all maximal cliques, not just optima of a
        # two-product or a previously chosen supplier family.
        candidates = [int(i) for i in fam if nb[i]&fm]
        if not candidates:
            literal_weight = 0
            for z,i in enumerate(fam):
                A,T,D = types[i]
                literal_weight += comb(m,A)*comb(v,D)
                for j in fam[z:]:
                    aa,ss,bb = types[j]
                    ones = max(0,m-A-aa)+(T&ss).bit_count()+max(0,D+bb-v)
                    zeros = max(0,A+aa-m)+h-(T|ss).bit_count()+max(0,v-D-bb)
                    assert ones>=p and zeros>=q
            recomputed = [K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
            assert literal_weight==ub>max(recomputed)
            wit = [types[i] for i in fam]
            print("VERIFIED WIN",dict(n=n,p=p,q=q,blocks=[m,h,v],
                  cells_holes_mask_hits=wit,size=literal_weight,splits=recomputed),flush=True)
            nodes.append([path,"win",wit])
            won = True
            break
        if len(candidates)>110:
            c = np.array(candidates)
            score = bad[np.ix_(c,fam)]@W[fam]
            ids = np.argsort(-score)[:55]
            ds = np.argsort(degree[c])[:30]
            ws = np.argsort(-W[c])[:25]
            candidates = list(map(int,c[np.unique(np.r_[ids,ds,ws])]))
        def quality(i):
            x = mass(fm&nb[i])
            y = mass(fm&forces(i))
            return min(x,y),x*y
        i = max(candidates,key=quality)
        nodes.append([path,"split",i]); stats["split"]+=1
        stack.append((path+"1",M & ~forces(i)))
        stack.append((path+"0",M & ~nb[i]))

    # Replay every leaf from its actual capacity allocation; subtrees not
    # visited by the deadline stay explicitly open.
    pending = {p0 for p0,_ in stack}
    log = {row[0]:row[1:] for row in nodes}
    def replay(path,M):
        if path in pending:
            return
        kind,data = log[path]
        if kind=="split":
            i = data
            assert M>>i&1
            return replay(path+"0",M&~nb[i]),replay(path+"1",M&~forces(i))
        if kind=="win":
            return
        sc = (1<<24) if kind=="cover" else 1
        budget = {i:weight[i]*sc for i in bits(M&pm)}
        unpaid = {i:weight[i]*sc for i in bits(M&~pm)}
        terms = data if kind=="cover" else ((z,[j,i]) for i,j,z in data)
        for z,group in terms:
            j,*gg = group
            assert z>0 and len(group)==len(set(group))
            budget[j]-=z
            assert budget[j]>=0
            for u,i in enumerate(gg):
                assert bad[j,i] and all(bad[i,k] for k in gg[:u])
                unpaid[i]-=z
        assert mass(M&pm)+sum(max(0,z) for z in unpaid.values())//sc<=B
    if not won:
        replay("",V)
    obj=dict(n=n,p=p,q=q,r=r,blocks=[m,h,v],types=types,benchmarks=bench,
             tree=nodes,pending=sorted(pending),cover_scale=1<<24)
    raw = json.dumps(obj,separators=(",",":")).encode()
    packed = gzip.compress(raw,mtime=0)
    (out/f"{p}-{q}-{h}.json.gz").write_bytes(packed)
    print("replayed search:",(p,q,h),stats,"pending",len(stack),"strict winner",won,
          "exact maximum" if not stack and not won else "benchmark",B,
          "certificate bytes",len(packed),"sha256",hashlib.sha256(raw).hexdigest(),
          "seconds",round(time.monotonic()-tic,2),flush=True)
    if (p,q,h)==(4,4,5) and not stack and len(packed)<6800:
        print("portable priority certificate (base85 gzip JSON):",
              base64.b85encode(packed).decode(),flush=True)
    return won

jobs = [(4,4,4,5,85),(8,10,3,5,40),(4,5,3,5,35),
        (4,4,4,7,85),(2,2,4,5,26)]
for p,q,r,h,seconds in jobs:
    if time.monotonic()-start>=270 or run(p,q,r,h,seconds):
        break
```
