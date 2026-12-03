```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
import random
import numpy as np
from sympy import divisors, totient

def mcl_cyclic_actions():
    G = 898128000
    rng = random.Random(22275)
    f = sum(1 << i for i in (0,1,5,6,7,9,11))
    code = [0]
    for i in range(12):
        c = f << i
        c |= (c.bit_count()%2) << 23
        code += [a^c for a in code]
    octads = [a for a in code if a.bit_count()==8]
    def bits(t): return [i for i in range(24) if t>>i&1]
    def mask(s): return sum(1<<int(i) for i in s)
    O = next(a for a in octads if a>>23)
    inside,outside = bits(O),bits(((1<<24)-1)^O)
    meet = [a for a in octads if (a&O).bit_count()==4]
    def sig(r,s): return frozenset(a&O for a in meet if a>>r&1 and a>>s&1)
    def lift(cycle):
        p = list(range(24))
        for a,b in zip(cycle,cycle[1:]+cycle[:1]): p[a]=b
        by={sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s]=by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        return np.array(p)
    seven = [i for i in inside if i!=23]
    coords=[np.array([(j+1)%23 for j in range(23)]+[23]),lift(seven[:3]),lift(seven)]
    w=np.ones(24,dtype=np.int16)
    w[23]=5
    X=np.zeros((276,24),dtype=np.int16)
    for i in range(23):X[i,i]=X[i,23]=4
    for j,o in enumerate(a for a in octads if a>>23):X[23+j,bits(o)]=2
    ix={v.tobytes():i for i,x in enumerate(X) for v in (x,w-x)}
    def perm(Y):return np.array([ix[v.tobytes()] for v in Y],dtype=np.uint16)
    m23=[perm(X[:,np.argsort(p)]) for p in coords]
    def sext(Y,T):
        t=mask(T)
        blocks=[bits(t)]+[bits(a^t) for a in octads if a&t==t]
        Z=Y.copy()
        for i,b in enumerate(blocks):
            s=Y[:,b].sum(axis=1,keepdims=True)
            assert np.all(s%2==0)
            Z[:,b]=(1 if i==0 else -1)*(Y[:,b]-s//2)
        return Z
    r=seven[0]
    p=lift([r,23,seven[1]])
    for triple in combinations([i for i in range(23) if i!=r],3):
        Y=sext(sext(np.vstack([w,X]),[23,*triple]),[r,*triple])[:,np.argsort(p)]
        assert np.array_equal(Y[0],w)
        extra=perm(Y[1:])
        if max(extra[:23])>=23:break
    else:raise ArithmeticError("no nonmonomial generator")
    def orbit(gs,b,E):
        queue,tr=[b],{b:E}
        for y in queue:
            for g in gs:
                z=int(g[y])
                if z not in tr:
                    tr[z]=g[tr[y]]
                    queue.append(z)
        return queue,tr
    def stab(gs,pts,tr,E,num):
        inv={y:np.argsort(t).astype(np.uint16) for y,t in tr.items()}
        out=[]
        for _ in range(20*num):
            y,g=rng.choice(pts),rng.choice(gs)
            s=inv[int(g[y])][g[tr[y]]]
            if np.any(s!=E):out.append(s)
            if len(out)==num:break
        return out
    E=np.arange(276,dtype=np.uint16)
    m22=stab(m23,*orbit(m23,0,E),E,9)
    st=stab(m23+[extra],*orbit(m23+[extra],0,E),E,30)
    for a in st:
        b=a[m22[0][np.argsort(a)]]
        if max(b[1:23])>=23:break
    else:raise ArithmeticError("no McL generator outside M22")
    gs=[(g[1:]-1).astype(np.uint16) for g in m22+[b]]
    E=np.arange(275,dtype=np.uint16)
    invgs=[np.argsort(g).astype(np.uint16) for g in gs]
    size,gen,ts=G,gs,[]
    while size>1:
        b=int(np.flatnonzero(gen[0]!=E)[0])
        pts,tr=orbit(gen,b,E)
        assert size%len(pts)==0
        size//=len(pts)
        ts.append(np.array(list(tr.values())))
        if size>1:gen=stab(gen,pts,tr,E,35)
    k=min(range(len(ts)+1),key=lambda j:max(prod(map(len,ts[:j])),prod(map(len,ts[j:]))))
    def compose(ts):
        a=E[None,:]
        for t in ts:a=a[:,t].reshape(-1,len(E))
        return np.ascontiguousarray(a)
    A,B=compose(ts[:k]),compose(ts[k:])
    Ai,Bi=(np.argsort(t,axis=1).astype(np.uint16) for t in (A,B))
    if len(B)>len(A):A,Ai,B,Bi=Bi,B,Ai,A
    assert len(A)*len(B)==G
    # In the certified McL inventory, order together with centralizer order
    # specifies a rational class. For each repeated order, memoize by
    # cycle shape when possible and use transporters to disambiguate.
    expected=[(1,G,1),(2,40320,22275),(3,29160,30800),(3,972,924000),
              (4,96,9355500),(5,750,1197504),(5,25,35925120),
              (6,360,2494800),(6,36,24948000),(7,14,128304000),
              (8,8,112266000),(9,27,66528000),(10,30,29937600),
              (11,11,163296000),(12,12,74844000),(14,14,128304000),
              (15,30,59875200),(30,30,59875200)]
    assert sum(c for d,z,c in expected)==G
    want={(d,z) for d,z,c in expected}
    V=2*X-w
    V=(V*np.sign(V@V[0])[:,None])[1:]
    adj=(V@V.T)<0
    assert all(np.array_equal(adj,adj[g[:,None],g]) for g in gs)
    def powers(a):
        pw=[E,a]
        while not np.array_equal(pw[-1],E):
            pw.append(a[pw[-1]])
            assert len(pw)<=65
        return pw
    def signature(a):
        seen=set()
        inv=[]
        for i in range(275):
            if i in seen:continue
            cyc=[]
            while i not in seen:
                cyc.append(i);seen.add(i);i=int(a[i])
            inv.append((len(cyc),int(adj[cyc[0],cyc].sum())))
        return tuple(sorted(inv))
    reps={(1,G):E}
    seen={signature(E)}
    p=E
    for it in range(2000):
        for j in range(rng.randrange(4,14)):p=rng.choice(gs)[p]
        pw=powers(p)
        o=len(pw)-1
        for j in range(1,o):
            if o%j:continue
            d=o//j
            if not any(z[0]==d and z not in reps for z in want):continue
            a=pw[j]
            sig0=signature(a)
            if sig0 in seen:continue
            seen.add(sig0)
            L=Counter(row.tobytes() for row in np.take_along_axis(B,a[Bi],axis=1))
            z=sum(L.get(row.tobytes(),0) for row in np.take_along_axis(Ai,a[A],axis=1))
            assert (d,z) in want
            reps[d,z]=a
        if len(reps)==len(want):break
    assert set(reps)==want
    del A,Ai,B,Bi
    def test(d,c,n):
        a=reps[d,c]
        def canon(a):
            if d==2:return a.tobytes()
            return min(a.tobytes(),a[a].tobytes())
        todo=[canon(a)]
        already=set(todo)
        for t in todo:
            u=np.frombuffer(t,dtype=np.uint16)
            for g,gi in zip(gs,invgs):
                q=canon(g[u[gi]])
                if q not in already:
                    already.add(q)
                    todo.append(q)
        assert len(todo)==n
        S=np.frombuffer(b''.join(todo),dtype=np.uint16).reshape(n,275)
        Si=S if d==2 else np.take_along_axis(S,S,axis=1)
        vals=[]
        for o,z,mass in expected:
            g=reps[o,z]
            total=0
            for k in range(0,n,512):
                U=S[k:k+512]
                gi=np.argsort(g)
                C=g[U[:,gi]]
                ok=np.all(C==U,axis=1)
                if d!=2:ok |= np.all(C==Si[k:k+512],axis=1)
                total+=int(ok.sum())
            vals.append(total)
        sizes=[v[2] for v in expected]
        D=sum(s for y,s in zip(vals,sizes) if not y)
        assert vals[0]==n and sum(y*s for y,s in zip(vals,sizes))==G
        rank=Fraction(sum(y*y*s for y,s in zip(vals,sizes)),G)
        deg=[1,22,231,252,770,770,896,896,1750,3520,3520,4500,4752,
             5103,5544,8019,8019,8250,8250,9625,9856,9856,10395,10395]
        assert sum(t*t for t in deg)==G
        possibilities=[]
        def rec(i,left,sq,used):
            if sq==0:
                if left==0:possibilities.append(used)
                return
            if left<=0 or i==len(deg):return
            rec(i+1,left,sq,used)
            for m in range(1,1+min(isqrt0(sq),left//deg[i])):
                rec(i+1,left-m*deg[i],sq-m*m,used+[(i,deg[i],m)])
        def isqrt0(s):return __import__('math').isqrt(s)
        assert rank.denominator==1
        rec(1,n-1,int(rank)-1,[])
        print("McL action on cyclic subgroups",d,"element centralizer",c,
              "index",n,"class values",vals,"rank",rank,"D",D,"delta",Fraction(D,G),
              "all dimension/rank solutions multiplicity-free",
              bool(possibilities) and all(all(m==1 for i,t,m in sol) for sol in possibilities),
              "number of dimension/rank solutions",len(possibilities),flush=True)
    test(2,40320,22275)
    test(3,29160,15400)

def co3_screen():
    # Complete cyclic-class inventory from turn 12. If K is a cyclic
    # subgroup with normalizer N and f fixed cosets, H contains f*h/N
    # conjugates of K. A met class thus costs at least phi(|K|)/gcd(h,N)
    # of H and covers phi(|K|)/N of G. Fractional knapsack is a rigorous
    # relaxation, not an assertion that any candidate subgroup exists.
    G=495766656000
    raw=[(7,252),(11,110),(18,108),(9,972),(6,2592),(3,699840),(2,2903040),
         (24,192),(12,192),(8,768),(6,8640),(4,3072),(20,80),(10,240),
         (5,6000),(4,46080),(22,110),(2,190080),(14,84),(24,192),(8,768),
         (10,80),(5,1200),(23,253),(12,144),(6,432),(3,58320),(30,240),
         (15,240),(12,576),(15,120),(21,252),(3,9072),(6,144),(9,486),
         (6,216),(8,128)]
    data=[(int(d),int(N),int(totient(d))) for d,N in raw]
    assert 1+sum(G//N*p for d,N,p in data)==G
    # The number of ordinary classes is at most 1 + sum(phi(d)),
    # but much smaller: |C_G(g)| must divide |G| and N/C divides phi(d).
    # Use the known number 42 only after checking against a weaker bound.
    def lower(h):
        budget=Fraction(h-1,h)
        covered=Fraction(1,G)
        goods=[]
        for d,N,p in data:
            if h%d:continue
            k=gcd(h,N)
            cost=Fraction(p,k)
            if cost>budget:continue
            goods.append((Fraction(k,N),cost))
        for value,cost in sorted(goods,reverse=True):
            used=min(budget,cost)
            covered+=value*used
            budget-=used
            if not budget:break
        return 1-covered
    ds=[int(h) for h in divisors(G) if G//int(h)>=276]
    for q in (Fraction(89,325),Fraction(2197,7425)):
        # No character-table input: an MF character has degree <=sqrt(kG).
        # k <= 1+sum(phi(d)) follows directly from the cyclic inventory.
        k=1+sum(p for d,N,p in data)
        eligible=[h for h in ds if G<=k*h*h]
        indices=sorted(G//h for h in eligible if lower(h)<q)
        print("Co3 quotient-index screen, threshold",q,"ordinary class cap",k,
              "index divisors eligible",len(eligible),"not excluded",len(indices),
              "unresolved indices <= 200000", [n for n in indices if n<=200000],flush=True)
co3_screen()
mcl_cyclic_actions()
```
