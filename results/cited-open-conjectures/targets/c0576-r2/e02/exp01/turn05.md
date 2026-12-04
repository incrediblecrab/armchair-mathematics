```python
from itertools import combinations, product
from fractions import Fraction
from math import comb, lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

E=frozenset(range(1,8))
P=list(map(frozenset,combinations(sorted(E),2)))
tri=sorted({frozenset((i,j,i^j)) for i,j in P},key=sorted)
H=tri+[E-t for t in tri]
flats=[frozenset()]+[frozenset([p]) for p in sorted(E)]+P+H+[E]
intervals=[(A,B,[F for F in flats if A<F<B]) for A in flats for B in flats if A<B]
pencils=[[j for j,F in enumerate(H) if L<=F] for L in P]
stars=[[[i for i,L in enumerate(P) if p in L and L<=F] for p in F] for F in H]
disj=[[(i,k) for i,k in combinations(range(21),2) if P[i]|P[k]<=F and not P[i]&P[k]] for F in H]
C2=lambda n:n*(n-1)//2
C3=lambda n:n*(n-1)*(n-2)//6

def certify(a,c,b):
    z=dict(zip(flats,[0]*8+c+b+[a]))
    maxden=1
    for A,B,mid in intervals:
        atoms=sorted(B-A)
        if not mid: continue
        inc=np.array([[int(p in F) for p in atoms] for F in mid])
        rhs=[z[F]-z[A] for F in mid]; budget=z[B]-z[A]
        s=linprog(np.zeros(len(atoms)),A_ub=-inc,b_ub=-np.array(rhs),
                  A_eq=[np.ones(len(atoms))],b_eq=[budget],bounds=(None,None),method='highs')
        if not s.success: return False,0
        w=[Fraction(float(x)).limit_denominator(10000) for x in s.x]
        assert sum(w)==budget and all(sum(x for p,x in zip(atoms,w) if p in F)>=r for F,r in zip(mid,rhs))
        maxden=max(maxden,lcm(*(x.denominator for x in w)))
    return True,maxden

def run(T):
    ii=[i for i,K in enumerate(P) if K<=T]
    oo=[i for i in range(21) if i not in ii]
    jT=H.index(T)
    vis={k:{i:j for j in pencils[k] for i in ii if P[i]<=H[j]} for k in oo}
    ip={j:i for i in ii for j in pencils[i] if j!=jT}
    # One representative for each singleton type, and pairs of exterior
    # lines in a common plane meeting T along a line.
    reps={}
    for s in (1,2):
        for S in combinations(oo,s):
            if s==2 and (P[S[0]]&P[S[1]]&T or not any(P[S[0]]|P[S[1]]<=A and len(A&T)==2 for A in H)): continue
            signature=(s,tuple(sorted(len(P[k]&T) for k in S)),len(set().union(*(vis[k] for k in S))))
            reps.setdefault(signature,S)
    found={}
    for sig,S in sorted(reps.items()):
        forced={i:j for k in S for i,j in vis[k].items()}
        if any(forced[i]!=j for k in S for i,j in vis[k].items()): continue
        for h in range(2,8):
            a=h+2
            def centers(vals,loads):
                t=len(vals)
                if t==len(ii):
                    yield vals
                    return
                i=ii[t]; K=P[i]
                mx=min([h-2*int(i in forced)]+[h-loads[p] for p in K]+
                       [h-v for j,v in zip(ii,vals) if not P[j]&K])
                for v in range(mx+1):
                    yield from centers(vals+[v],{p:u+v*(p in K) for p,u in loads.items()})
            for vals in centers([],{p:0 for p in T}):
                x=dict(zip(ii,vals))
                ext=[1-h+sum(x[i] for i in vis[k]) for k in S]
                if sum(ext)>=0: continue
                base=C2(h)-sum(map(C2,vals))
                target=base+sum(ext)
                if target<=0: continue
                free=[i for i in ii if i not in forced and 0<x[i]<=h-2]
                for flags in product(range(2),repeat=len(free)):
                    marks=[i for i in free if flags[free.index(i)]]
                    if sum(x[i] for i in list(forced)+marks)!=target: continue
                    for js in product(*[[j for j in pencils[i] if j!=jT] for i in marks]):
                        ori=dict(forced,**{}); ori.update(zip(marks,js))
                        c=[x.get(i,2*int(i in S)) for i in range(21)]
                        b=[(h if j==jT else x[ip[j]]+2*int(ori.get(ip[j])==j)
                            if j in ip else 2*int(any(P[k]<=H[j] for k in S))) for j in range(14)]
                        uc=[c[i] if i in ii or i in S else 1 for i in range(21)]
                        ub=[(h if j==jT else min(h,x[ip[j]]+(2*int(ori[ip[j]]==j) if ip[j] in ori else 1))
                             if j in ip else min(h,2)) for j in range(14)]
                        while True:
                            for j in range(14):
                                b[j]=max([b[j]]+[sum(c[i] for i in ids) for ids in stars[j]]+[c[i]+c[k] for i,k in disj[j]])
                            old=c.copy()
                            for i,ids in enumerate(pencils):
                                c[i]=max(c[i],(sum(b[j] for j in ids)-a+1)//2)
                            if any(t>u for t,u in zip(c+b,uc+ub)) or c==old: break
                        if any(t>u for t,u in zip(c+b,uc+ub)): continue
                        B=[sum(b[j] for j in js0) for js0 in pencils]
                        V=a**3-sum(v**3 for v in b)-sum(3*(a-y)*v*v+4*v**3 for y,v in zip(B,c))
                        if V<=0: continue
                        Q=C3(a-1)-sum(map(C3,b))+sum((1-a+y)*C2(v)-4*C3(v+1) for y,v in zip(B,c))
                        assert Q==0
                        passed,den=certify(a,c,b)
                        if not passed: continue
                        mult={i:sum(i in vis[k] for k in S) for i in ii}
                        d=h+1-len(S); r=[x[i]+int(i in ori)-mult[i] for i in ii]
                        assert C2(d-1)-sum(map(C2,r))==Q
                        found[sig]=(a,V,base,target,ext,d,r,d*d-sum(t*t for t in r),den,
                                    [(sorted(K),v) for K,v in zip(P,c) if v],
                                    [(sorted(A),v) for A,v in zip(H,b) if v])
                        break
                    if sig in found: break
                if sig in found: break
            if sig in found: break
    print("T",sorted(T),"support types tested",len(reps),"simultaneously sharp types",len(found),flush=True)
    for k,out in found.items(): print(k,out,flush=True)

print("intervals",len(intervals),"output: (a,V,central slack,mark charge,exterior terms,reduced degree, reduced weights,reduced square,max witness denominator,positive c,positive b)")
run(tri[0])
run(E-tri[0])
```
