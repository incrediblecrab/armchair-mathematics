```python
from math import comb
from functools import cache
from pathlib import Path
from collections import Counter
import gzip, json, tempfile, time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-one-sided17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(n,t):
    r,e = divmod(n-t,2)
    return (1 << e)*sum(C(n-e,i) for i in range(r+1))

@cache
def AK(n,k,t):
    if t<=max(0,2*k-n):
        return C(n,k)
    if t>k:
        return 0
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i) for i in range(t+r,k+1))
               for r in range((n-t)//2+1))

def run(p,q,r,limit):
    # Hold only the union-side threshold fixed. Allow EVERY trade in
    # the whole downset |y|<=t; neither the number of replacements nor
    # their intersection-side supplier is restricted.
    deadline=min(start+275,time.monotonic()+limit)
    n=p+q+17
    t=8-r
    v=q+2*t
    m=n-v
    split=[K(i,p)*K(n-i,q) for i in range(p,n-q+1)]
    B=max(split)
    K0=K(m,p)
    assert K0*sum(C(v,j) for j in range(t+1))==B
    M=1<<m
    masks=np.arange(M,dtype=np.int32)
    pop=np.array([i.bit_count() for i in range(M)],np.int16)
    rev=np.zeros(M,np.int32)
    for i in range(m):
        rev|=((masks>>i)&1)<<(m-1-i)
    simp=np.lexsort((-rev,pop))
    idx=np.empty(M,np.int32);idx[simp]=np.arange(M)
    assert np.array_equal(simp[::-1],(M-1)^simp)
    # Compress the increasing hull on X only (paper, Lemma 2.11).
    # All y-fibers are final simplicial segments, denoted by their
    # lengths. cross[h,s] is the largest possible partner length for
    # cross h-intersection on X, by the exact Harper neighborhood.
    hood=np.arange(M+1,dtype=np.int32)
    for i in range(m):
        hood[1:]=np.maximum(hood[1:],idx[simp^(1<<i)]+1)
    hood=np.maximum.accumulate(hood)
    cross=[np.full(M+1,M,np.int32)]
    nb=np.arange(M+1,dtype=np.int32)
    for h in range(1,p+1):
        cross.append(M-nb)
        nb=hood[nb]
    assert max(np.flatnonzero(cross[p]>=np.arange(M+1)))==K0

    # G[s,j]={j-sets y whose compressed fiber has length >=s}.
    # For two levels whose fibers demand h common points in Y,
    # their rank families must be cross h-intersecting. For every
    # i+j=h-1 their i- and j-fold lower shadows must cross-intersect.
    # Kruskal-Katona: minimum lower shadow of each size is colex.
    # The disjoint neighborhood size is the lower shadow of the
    # complements; hence the following integer table bounds both
    # occupancies simultaneously, without assuming lex symmetry.
    universe=np.arange(1<<v,dtype=np.int32)
    yp=np.array([i.bit_count() for i in range(1<<v)],np.int16)
    ranks=[universe[yp==j] for j in range(v+1)]
    @cache
    def shadow(j,k):
        assert k<=j
        z=np.zeros(len(ranks[j])+1,np.int32)
        if k==j:
            return np.arange(len(z),dtype=np.int32)
        # New k-subsets when the j-set at position a enters colex
        # are exactly those not covered by an earlier j-set.
        seen=set()
        from itertools import combinations
        for a,s0 in enumerate(ranks[j],1):
            s=int(s0)
            for inds in combinations([i for i in range(v) if s>>i&1],k):
                seen.add(sum(1<<i for i in inds))
            z[a]=len(seen)
        return z

    # Compute colex shadow sizes via the Macaulay representation instead
    # for the large complement levels (no enumeration of their subsets).
    @cache
    def sh(j,k):
        if j==k:
            return np.arange(C(v,j)+1,dtype=np.int32)
        if not k:
            ans=np.ones(C(v,j)+1,dtype=np.int32);ans[0]=0
            return ans
        ans=np.zeros(C(v,j)+1,np.int32)
        for z in range(1,len(ans)):
            rem=z
            h=v
            for b0 in range(j,0,-1):
                while C(h,b0)>rem:
                    h-=1
                ans[z]+=C(h,b0-j+k)
                rem-=C(h,b0)
                if not rem:
                    break
                h-=1
        return ans
    for j in range(min(4,t)+1):
        for k in range(j+1):
            assert np.array_equal(sh(j,k),shadow(j,k))
    @cache
    def partner(j,k,h):
        levels=np.arange(C(v,j)+1,dtype=np.int32)
        allowed=np.full(len(levels),C(v,k),np.int32)
        if h>min(j,k):
            allowed[1:]=0
            return allowed
        for i in range(h):
            a,b=j-i,k-(h-1-i)
            na=sh(j,a)
            # If at least one a-set is present, its disjoint b-sets
            # lie in a lower shadow of (v-a)-sets.
            if b<=v-a:
                forbid=sh(v-a,b)[na]
                cap=C(v,b)-forbid
                allowed=np.minimum(allowed,np.searchsorted(sh(k,b),cap,side="right")-1)
        return allowed

    def solve(gridstep,branch_budget):
        # Costs use EXACT inside breakpoints. Outside rewards round UP
        # within each band. Consequently even an incomplete grid gives
        # a rigorous upper bound; an optimizer is not automatically a family.
        outside=np.unique(np.r_[K0+1,np.arange(K0+1,M+1,gridstep),
                               [K0+i for i in (2,3,4,8,16,32) if K0+i<=M],
                               [K(m,z)+1 for z in range(1,p) if K(m,z)<M],M])
        interior={1,K0+1}
        for z in range(1,p+1):
            interior.update(int(u)+1 for u in cross[z][outside] if 0<=u<K0)
        inside=np.array(sorted(interior)[:-1],dtype=np.int32)
        levels=np.r_[inside,outside].astype(np.int32)
        widths=np.diff(np.r_[levels,M+1]).astype(np.int64)
        ni=len(inside)
        d=len(levels)
        caps=np.zeros((d,t+1),np.int32)
        blocks={}
        node=2
        for i,l in enumerate(levels):
            need=max([0]+[p-z+1 for z in range(1,p+1) if cross[z][l]<l])
            for j in range(t+1):
                caps[i,j]=AK(v,j,need)
                A=np.arange(node,node+caps[i,j],dtype=np.int32)
                blocks[i,j]=A
                node+=len(A)
        if node>650000:
            print("grid deferred (node limit)",gridstep,node,flush=True)
            return
        src,snk=0,1
        base=B
        outs=int(sum(int(widths[i])*int(caps[i].sum()) for i in range(ni,d)))
        inf=min(outs,base)+1
        assert max(inf,outs,base)<2**31
        us=[];vs=[];cs=[]
        def edge(u,v,c=inf):
            u,v=np.broadcast_arrays(np.asarray(u,np.int32),np.asarray(v,np.int32))
            if u.size:
                us.append(u.ravel());vs.append(v.ravel())
                cs.append(np.broadcast_to(np.asarray(c,np.int64),u.shape).ravel())
        for i in range(d):
            for j in range(t+1):
                A=blocks[i,j]
                if i<ni:
                    edge(A,snk,widths[i])
                    edge(A[:-1],A[1:])
                    if i+1<ni:
                        edge(A,blocks[i+1,j])
                else:
                    edge(src,A,widths[i])
                    edge(A[1:],A[:-1])
                    if i>ni:
                        edge(A,blocks[i-1,j][:len(A)])
                    for k in range(t+1):
                        emitted=set()
                        for h in range(1,p+1):
                            v0=int(cross[p-h+1][levels[i]])+1
                            di=int(np.searchsorted(inside,v0))
                            if di>=ni:
                                continue
                            forbid=partner(j,k,h)[1:len(A)+1]
                            # Coalesce duplicate implications from different
                            # h before assembling the sparse integer graph.
                            key=(di,forbid.tobytes())
                            if key in emitted:
                                continue
                            emitted.add(key)
                            mask=forbid<len(blocks[di,k])
                            edge(A[mask],blocks[di,k][forbid[mask]])
        G=csr_matrix((np.concatenate(cs),(np.concatenate(us),np.concatenate(vs))),
                     shape=(node,node))
        # Parallel implication arcs need only one infinite capacity.
        G.data=np.minimum(G.data,inf)
        del us,vs,cs
        stack=[("",[])]
        log=[]; leaves=0; best_root=None
        while stack and len(log)<branch_budget and time.monotonic()<deadline:
            path,excluded=stack.pop()
            if excluded:
                G0=G+csr_matrix((np.full(len(excluded),inf,np.int64),
                      (excluded,np.full(len(excluded),snk))),shape=G.shape)
            else:
                G0=G
            ff=maximum_flow(G0,src,snk)
            R=G0-ff.flow;R.eliminate_zeros()
            reach=np.zeros(node,bool)
            reach[breadth_first_order(R,src,return_predecessors=False)]=True
            assert not reach[snk]
            val=int(ff.flow_value)
            assert int(G0[reach][:,~reach].sum())==val
            ub=base+outs-val
            if best_root is None:
                best_root=ub
                print("case",(n,p,q),"fixed tail",v,"radius",r,"grid",gridstep,
                      "nodes/arcs",node,G.nnz,"all-outsider gain bound",ub-B,flush=True)
            if ub<=B:
                leaves+=1
                fc=ff.flow.tocoo()
                active=fc.data>0
                u,vv,w=fc.row[active],fc.col[active],fc.data[active].astype(np.int64)
                assert (w<=np.asarray(G0[u,vv]).ravel()).all()
                net=np.zeros(node,np.int64)
                np.add.at(net,u,w);np.add.at(net,vv,-w)
                assert net[src]==val and net[snk]==-val and not net[2:].any()
                np.savez_compressed(out/f"{p}-{q}-{r}-{gridstep}-{path or 'root'}.npz",
                                    u=u,v=vv,w=w,excluded=excluded,levels=levels,
                                    p=p,q=q,r=r,flow=val,base=B,reward=outs)
                log.append([path,"cut",ub])
                continue
            cnt=np.array([[int(reach[blocks[i,j]].sum()) for j in range(t+1)]
                          for i in range(ni,d)])
            # Branch on two incompatible outside threshold events. At a
            # fixed rank all events are nested in both threshold and count.
            best=None
            for ii,i in enumerate(range(ni,d)):
                for h in range(1,p+1):
                    ll=max(ni,int(np.searchsorted(levels,int(cross[p-h+1][levels[i]])+1)))
                    if ll>=d:
                        continue
                    for j in range(t+1):
                        A=int(cnt[ii,j])
                        if not A:
                            continue
                        for k in range(t+1):
                            bmax=int(cnt[ll-ni,k])
                            f=partner(j,k,h)
                            if bmax<=f[A]:
                                continue
                            left=int(np.searchsorted(-f,-bmax,side="right"))
                            for x in (left,(A+left)//2,A):
                                if x<1 or x>A:
                                    continue
                                y=int(f[x])+1
                                if y>bmax:
                                    continue
                                u=int(blocks[i,j][x-1]);v0=int(blocks[ll,k][y-1])
                                score=min((A-x+1)*int(widths[i]),
                                          (bmax-y+1)*int(widths[ll]))
                                cand=(score,u,v0)
                                if best is None or cand>best:
                                    best=cand
            if best is None:
                log.append([path,"open-relaxation",ub])
                continue
            _,u,v0=best
            log.append([path,"cannot-both",u,v0])
            stack.append((path+"0",excluded+[u]))
            if u!=v0:
                stack.append((path+"1",excluded+[v0]))
        unclosed=len(stack)+sum(row[1]=="open-relaxation" for row in log)
        print("decision",p,q,gridstep,"nodes visited",len(log),"flow leaves",leaves,
              "open",unclosed,"benchmark",B,flush=True)
        with gzip.open(out/f"tree-{p}-{q}-{r}-{gridstep}.json.gz","wt") as f:
            json.dump(dict(levels=levels.tolist(),tree=log,pending=stack,
                           split_counts=split,root=best_root),f)
        return best_root is not None and not unclosed

    for bands in (24,72,200,600):
        if time.monotonic()>=deadline:
            break
        if solve(max(1,(M-K0+bands-1)//bands),17 if bands<200 else 7):
            print("all trades closed with only union threshold fixed",
                  (n,p,q),"exact count",B,flush=True)
            break

for args in [(4,4,4,95),(4,5,3,62),(5,4,5,48),(2,2,4,45),(3,4,3,21)]:
    if time.monotonic()-start>267:
        break
    run(*args)
```
