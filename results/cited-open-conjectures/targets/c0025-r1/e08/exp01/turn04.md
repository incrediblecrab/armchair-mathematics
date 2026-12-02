```python
from pathlib import Path
from collections import Counter
from itertools import product
from math import gcd, lcm
from fractions import Fraction
from random import Random
import numpy as np
import time

def run():
    start = time.monotonic()
    rng = Random(104729)
    I = np.arange(1782, dtype=np.int16)
    H, G, expected = 251596800, 448345497600, 218963130880
    def inv(p):
        a = np.empty_like(p)
        a[p] = np.arange(len(p),dtype=np.int16)
        return a
    def ev(gs,w):
        a = np.arange(len(gs[0]),dtype=np.int16)
        for i in w: a = gs[i][a]
        return a
    def orbs(gs):
        left = set(range(len(gs[0]))); ans = []
        while left:
            x=min(left); todo=[x]; left.remove(x)
            for x in todo:
                for p in gs:
                    y=int(p[x])
                    if y in left: left.remove(y); todo.append(y)
            ans.append(todo)
        return ans
    def trans(gs,x):
        ii=np.arange(len(gs[0]),dtype=np.int16)
        pos=np.full(len(ii),-1,dtype=np.int16); pos[x]=0
        pts=[x]; rows=[ii]
        for j,u in enumerate(pts):
            for p in gs:
                v=int(p[u])
                if pos[v]<0:
                    pos[v]=len(rows);pts.append(v);rows.append(p[rows[j]])
        return pos,np.array(rows)
    def setorb(seed,gens,cap):
        rows=[np.sort(np.array(seed,dtype=np.int16))]
        pos={rows[0].tobytes():0}; maps=[]
        for row in rows:
            m=[]
            for g in gens:
                v=np.sort(g[row]); k=v.tobytes()
                if k not in pos:
                    assert len(rows)<cap
                    pos[k]=len(rows); rows.append(v)
                m.append(pos[k])
            maps.append(m)
        assert len(rows)==cap
        return np.array(rows),np.array(maps,np.int16).T.copy()
    w=tuple(map(int,"232542442145324442152350503111401130450422520"))
    v=tuple(map(int,"143541540401211303322133344533041400204351351"))
    cache=Path("suz1782_incidence_v3.npz")
    if cache.exists():
        with np.load(cache) as f:
            gs,T,L = (f[k] for k in ("gs","T","L"))
    else:
        mul=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],np.uint8)
        wt=4**np.arange(6)
        V=((np.arange(4096)[:,None]//wt)%4).astype(np.uint8)
        canon=np.minimum.reduce([mul[t,V].astype(int)@wt for t in (1,2,3)])
        P=np.unique(canon[1:]); lookup=np.searchsorted(P,canon); X=V[P]
        def perm(Y): return lookup[Y.astype(int)@wt].astype(np.int16)
        A=[]
        for t in (1,2):
            Y=X.copy();Y[:,0]^=mul[t,X[:,1]];Y[:,4]^=mul[t,X[:,3]]
            A.append(perm(Y))
            Y=X.copy();Y[:,0]^=mul[mul[t,t],X[:,3]]
            Y[:,4]^=mul[t,X[:,2]];Y[:,5]^=mul[t,X[:,1]]
            A.append(perm(Y))
        A.extend([perm(X[:,[1,2,0,4,5,3]]),perm(X[:,[3,4,5,0,1,2]])])
        L,B=setorb([lookup[k] for k in (1,256,257,513,769)],A,1365)
        S,= [a for a in orbs([ev(B,w),ev(B,v)]) if len(a)==315]
        T,C=setorb(S,B,416)
        gs=np.concatenate((np.zeros((6,1),np.int16),C+1,B+417),axis=1)
    J=[ev(gs,w),ev(gs,v)]
    oo=orbs(J)
    print("edge stabilizer orbits",[(min(o),len(o)) for o in oo],flush=True)

    M=np.zeros((1782,1782),bool)
    M[0,1:417]=True;M[1:417,0]=True
    nb,=[o for o in oo if len(o)==100]
    _,uu=trans(gs,1)
    for p in uu: M[p[1],p[nb]]=True
    for i,ls in enumerate(T,1):
        M[i,417+ls]=True; M[417+ls,i]=True
    stars=[set() for _ in range(1365)]
    for i,ls in enumerate(L):
        for x in ls: stars[x].add(i)
    near=[set.union(*(stars[x] for x in ls)) for ls in L]
    for i,s in enumerate(near):
        d2=set.union(*(near[j] for j in s))-s
        assert len(d2)==320
        M[417+i,[417+j for j in d2]]=True
    assert np.array_equal(M,M.T) and np.all(M.sum(1)==416)

    # Intertwiners for J2 on the edge endpoints, their common neighbors,
    # their two sets of private neighbors, and the remaining vertices.
    def inter(src,dst):
        out=[]
        for y in sorted(dst):
            mp={src[0]:y}; todo=[src[0]]
            for a in todo:
                b=mp[a]
                for h in J:
                    aa,bb=int(h[a]),int(h[b])
                    if aa in mp:
                        if mp[aa]!=bb: break
                    else: mp[aa]=bb; todo.append(aa)
                else: continue
                break
            else:
                if len(mp)==len(src): out.append(mp)
        return out
    common,=[o for o in oo if len(o)==100]
    far,=[o for o in oo if len(o)==1050]
    u,vv=sorted([o for o in oo if len(o)==315],key=min)
    lists=[inter(common,common),inter(far,far),inter(u,vv),inter(vv,u)]
    print("intertwiner counts",list(map(len,lists)),flush=True)
    flips=[]
    for comb in product(*lists):
        c=I.copy();c[0],c[1]=1,0
        for mp in comb:
            for a,b in mp.items(): c[a]=b
        if np.array_equal(M,M[np.ix_(c,c)]): flips.append(c)
    assert flips, "no edge flip centralizing J2"
    c=flips[0]
    gg=list(gs)+[c[h[inv(c)]] for h in gs]
    gpos,gt=trans(gg,0); assert len(gt)==1782
    gti=np.array([inv(r) for r in gt])
    print("verified flips, orbit of 0",len(flips),len(gt),flush=True)

    def cycs(p):
        seen=bytearray(1782); a=[]
        for x in range(1782):
            if seen[x]: continue
            row=[]
            while not seen[x]:
                seen[x]=1;row.append(x);x=int(p[x])
            a.append(row)
        return a
    def power(g,k):
        p=I
        while k:
            if k&1: p=g[p]
            k//=2
            if k: g=g[g]
        return p
    def pkey(g,sh):
        return sh,int(np.count_nonzero(M[I,g]))
    # Sample only to discover representatives. Exact orbit sizes and
    # comparison to the independently enumerated D certify completeness.
    found={}
    for i in range(3800):
        word=tuple(rng.randrange(12) for _ in range(31))
        p=ev(gg,word)
        if np.any(p==I): continue  # no power of a vertex fixer is a derangement
        ls=Counter(map(len,cycs(p))); n=lcm(*ls)
        for k in range(1,n):
            if any(k%d==0 for d in ls): continue
            ll=Counter()
            for d,m in ls.items():
                e=gcd(d,k);ll[d//e]+=e*m
            sh=tuple(sorted(ll.items()))
            q=power(p,k); key=pkey(q,sh)
            if key not in found: found[key]=(q,word,k)
    def fsort(k): return (lcm(*(d for d,m in k[0])),k)
    ks=sorted(found,key=fsort)
    print("observed derangement signatures (cycle lengths:counts, adjacency trace):",
          ks,flush=True)
    fn=Path("suz1782_global_v4.npz")
    if not fn.exists():
        np.savez_compressed(fn,gs=gs,gg=np.array(gg),M=M,
                            reps=np.array([found[k][0] for k in ks]))
    # Make the orbit of 0 a longest cycle. For a transporter g -> h,
    # mapping 0 to y forces g^i(0) -> h^i(y).
    def normalize(g):
        row=max(cycs(g),key=len); ri=gpos[row[0]]
        return gti[ri][g[gt[ri]]]
    def sol(g):
        orbit=[0]
        while g[orbit[-1]]!=0: orbit.append(int(g[orbit[-1]]))
        def mkchain():
            gens=list(gs); order=H; steps=[]; tail=[]; base=[0]
            points=list(orbit[1:])
            while order!=1:
                incycle=bool(points)
                if incycle: x=points.pop(0)
                else:
                    moved=np.flatnonzero(gens[0]!=I)
                    if len(moved)==0: return
                    x=int(rng.choice(moved))
                pos,rows=trans(gens,x); n=len(rows)
                if order%n: return
                if n>1: base.append(x)
                elif not incycle: return
                if incycle: steps.append((x,pos,[inv(p) for p in rows]))
                else: tail.append(rows)
                if n==1: continue
                order//=n
                if order==1: break
                new=[]
                for _ in range(32):
                    p=rows[rng.randrange(n)]
                    s=rng.choice(gens)
                    q=inv(rows[pos[s[p[x]]]])[s[p]]
                    if q[x]!=x: raise AssertionError("Schreier")
                    if np.any(q!=I): new.append(q)
                if not new: return
                gens=new
            return steps,tail,np.array(base,dtype=np.int16)
        for _ in range(30):
            ch=mkchain()
            if ch: break
        else: raise RuntimeError("could not certify base")
        steps,tail,base=ch
        svals=np.array([np.r_[base,g[base]]],dtype=np.int16)
        for rows in reversed(tail):
            svals=np.concatenate([r[svals] for r in rows])
        k=len(base); SX=svals[:,:k]; SGX=svals[:,k:]
        def count(h,first=False):
            total=0
            for row in cycs(h):
                if len(row)!=len(orbit): continue
                for y in row:
                    ri=gti[gpos[y]]; z=y
                    for x,pos,vs in steps:
                        z=h[z]; j=pos[ri[z]]
                        if j<0: break
                        if len(vs)>1: ri=vs[j][ri]
                    else:
                        if len(svals)==1:
                            m=int(np.array_equal(ri[h[base]],g[ri[base]]))
                        else:
                            r=inv(ri)
                            ix=np.flatnonzero(r[SGX[:,0]]==h[r[SX[:,0]]])
                            for j in range(1,k):
                                if not len(ix): break
                                ix=ix[r[SGX[ix,j]]==h[r[SX[ix,j]]]]
                            m=len(ix)
                        if first and m: return 1
                        total+=m
            return total
        return count
    covered=set(); total=0; d11=0; cert=[]
    for key in ks:
        if key in covered: continue
        p,w,e=found[key]; g=normalize(p)
        sh,tr=key
        n=lcm(*(d for d,m in sh))
        units=[i for i in range(1,n) if gcd(i,n)==1]
        solver=sol(g)
        cent=solver(g)
        assert cent>0 and G%cent==0
        size=G//cent
        normal=[1]; bypow={i:power(g,i) for i in units}
        for i in units[1:]:
            if pkey(bypow[i],sh)!=key: continue
            if solver(bypow[i],True): normal.append(i)
        missing=set(units); reps=[]
        while missing:
            i=min(missing); reps.append(i)
            missing.difference_update((i*j)%n for j in normal)
        assert len(normal)*len(reps)==len(units)
        covered.update(pkey(q,sh) for q in bypow.values())
        total+=len(reps)*size
        if n==11: d11+=len(reps)*size
        cert.append((n,sh,tr,cent,size,reps,normal))
        print("CYCLIC FAMILY",cert[-1],"running D",total,
              "seconds",round(time.monotonic()-start,1),flush=True)
    print("D11, other, total, independent D minus total:",
          d11,total-d11,total,expected-total,flush=True)
run()
```
