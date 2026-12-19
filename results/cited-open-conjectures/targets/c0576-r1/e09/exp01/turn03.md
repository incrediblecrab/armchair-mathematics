```python
from itertools import combinations, permutations, product
import numpy as np
from collections import Counter

def mask(s): return sum(1 << (int(i)-1) for i in s)
def name(S): return ''.join(str(i+1) for i in range(8) if S>>i&1)
def sub(S,T): return S&T==S
p=[1<<i for i in range(8)]
L=[i|j for i,j in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quads={i|j for i,j in combinations(pairs,2)}-{mask("1357")}
H=sorted(quads|{i|j|k for i,j,k in combinations(p,3) if not any(sub(i|j|k,F) for F in quads)})
def image(S,f): return sum(1<<f[i] for i in range(8) if S>>i&1)
aut=[f for f in permutations(range(8)) if {image(F,f) for F in quads}==quads]
def internal(T,m):
    I=[i for i in L if sub(i,T)]
    out=[]
    def go(x):
        j=len(x)
        if j==len(I):
            out.append(x); return
        ub=min([m-sum(y for i,y in zip(I,x) if i&q) for q in p if I[j]&q]
               +[m-y for i,y in zip(I,x) if not i&I[j]])
        for v in range(ub+1): go(x+(v,))
    go(())
    return I,np.array(out,dtype=np.int32)
def marked(T):
    out=[q for q in p if not T&q]
    pure={()}
    for q in out:
        star=sorted(q|s for s in out if q!=s)
        for k in range(1,len(star)+1): pure.update(combinations(star,k))
    crosses=[[0]+[s|q for q in out] for s in p if T&s]
    stab=[{i:image(i,f) for i in L} for f in aut if image(T,f)==T]
    seen=set()
    for x in product(*crosses):
        for y in pure:
            B=tuple(sorted(y+tuple(i for i in x if i)))
            if B in seen: continue
            orb={tuple(sorted(f[i] for i in B)) for f in stab}
            seen.update(orb)
            B=min(orb)
            hit={F for F in H if F!=T and any(sub(i,F) for i in B)}
            common={}
            for S in tuple(hit)+B:
                U=S&T
                common[U]=common.get(U,255)&(S&~T)
            if all(common.values()): yield B,hit,len(orb)
def test(T):
    I,X=internal(T,11)
    idx={i:j for j,i in enumerate(I)}
    counts=Counter(); byN=Counter(); minima={}
    S2=(X*(X-1)//2).sum(axis=1)
    for B,hit,mult in marked(T):
        counts["marked orbits"]+=1;counts["marked raw"]+=mult
        # The planes in hit have exactly c=h(T&H)+2. All other
        # planes have c=h(T&H)+g with 0<=g<=2. At each internal
        # line, sum g<=2. Euler minimization uses g=2 if possible.
        allow=np.ones(len(X),dtype=bool)
        n=np.zeros(len(I),dtype=np.int32)
        for F in hit:
            U=T&F; Bf=[i for i in B if sub(i,F)]
            for q in p:
                if not q&F: continue
                need=2*sum(bool(q&i) for i in Bf)
                if U in idx and not q&U: allow&=X[:,idx[U]]>=need-2
                elif need>2: allow[:]=False
            if len(Bf)>=2:
                if U in idx: allow&=X[:,idx[U]]>=2
                else: allow[:]=False
            if U in idx:
                n[idx[U]]+=len(Bf); allow&=X[:,idx[U]]<=9
        if not allow.any(): continue
        for q in p:
            load=2*sum(bool(q&i) for i in B)
            if load: allow&=X[:,[j for j,i in enumerate(I) if q&i]].sum(axis=1)<=13-load
        # min possible P, before simultaneously imposing all other nef cuts
        low=55-S2-(X*(X<=9)).sum(axis=1)-10*len(B)+X@n
        counts["pairs"]+=int(allow.sum())
        keep=allow&(low<0)
        counts["negative bound pairs"]+=int(keep.sum())
        if allow.any():
            minima[len(B)]=min(minima.get(len(B),999),int(low[allow].min()))
        byN[len(B)]+=int(keep.sum())
    print(name(T),"internal",len(X),dict(counts),"low minima",sorted(minima.items()),
          "negative by N",sorted(byN.items()),flush=True)
for T in map(mask,("123","124","135","2468","1256")): test(T)
```
