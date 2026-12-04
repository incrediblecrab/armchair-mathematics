```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np

def space(a):
    w=3**np.arange(a,dtype=int)
    g=(np.arange(3**a)[:,None]//w%3).astype(np.int16)
    return w,g

def rr(M):
    M=np.array(M,dtype=np.int16,ndmin=2)%3; k=0; pi=[]
    for j in range(M.shape[1]):
        p=next((i for i in range(k,len(M)) if M[i,j]),None)
        if p is None: continue
        M[[p,k]]=M[[k,p]]; M[k]=M[k]*M[k,j]%3
        v=M[:,j].copy(); v[k]=0
        M=(M-v[:,None]*M[k])%3; pi.append(j); k+=1
        if k==len(M): break
    return M[:k],pi

def rank3():
    w,g=space(3); base=[0,1,3,9]; seen=set(); out=[]
    def orbit(A):
        sites=set(A)
        for o in sites:
            U=(g[A]-g[o])%3
            for bs in combinations(sites-{o},3):
                B=(g[list(bs)]-g[o])%3
                if len(rr(B)[1])<3: continue
                inv=np.empty(27,int); inv[(g@B%3)@w]=np.arange(27)
                C=g[inv[U@w]]
                for s in permutations(range(3)): seen.add(tuple(sorted(C[:,s]@w)))
    for v in combinations_with_replacement(range(27),4):
        last=int(((-1-g[list(v)].sum(axis=0))%3)@w); A=base+list(v)+[last]
        if tuple(sorted(A)) in seen: continue
        if any(np.all((g[A[i]]+g[A[j]]+g[A[k]])%3==0)
               for i,j,k in combinations(range(9),3)): continue
        orbit(A); out.append(A)
    return out

R4=[[0,1,3,9,27]+s for s in
    [[0,1,3,76],[0,1,4,75],[0,1,12,67],[0,1,13,66],[0,4,10,66],
     [0,4,13,63],[0,4,14,65],[0,13,32,38],[4,10,14,55],[4,10,28,41],
     [4,10,30,36],[4,10,31,38],[4,13,32,43],[13,41,69,77]]]

def big(a):
    t=7-a; w,g=space(t); seen=set(); out=[]
    maps=[]
    for v in product(range(3),repeat=t*t):
        M=np.array(v,int).reshape(t,t)
        if len(rr(M)[1])==t:
            maps.extend(((g@M+b)%3)@w for b in g)
    for seq in combinations_with_replacement(range(len(g)),9):
        if seq in seen: continue
        D=np.vstack((np.ones(9,int),g[list(seq)].T))
        if np.any(D.sum(axis=1)%3): continue
        R,pi=rr(D)
        if len(pi)!=len(D): continue
        seen.update(tuple(sorted(f[list(seq)])) for f in maps)
        V=np.array(list(product(range(3),repeat=len(D))))@D%3
        if np.any(((V==1).sum(axis=1)==3)&((V==2).sum(axis=1)==0)): continue
        free=sorted(set(range(9))-set(pi)); K=np.zeros((len(free),9),int)
        K[:,free]=np.eye(len(free),dtype=int); K[:,pi]=-R[:,free].T%3
        E=[np.ones(9,int)]
        for row in K:
            if len(rr(E+[row])[1])>len(E): E.append(row)
        out.append((np.array(E[1:]).T@space(a)[0]).tolist())
    return out

def spectra(a,A):
    w,g=space(a)
    F=np.zeros((10,len(g)),bool); F[0,0]=True
    for z in A: F[1:] |= F[:-1][:,((g-g[z])%3)@w]
    assert F[9,0] and not F[3,0]
    return np.unique((1<<np.arange(10))@F)

# For each universal pair compute exactly which deletion cells contain
# the whole product of the two direction spaces. If it is full before
# the spaces are mapped into one ambient flat, it is full after gluing.
def cells(X,Y):
    v=np.ones((19,3),bool)
    for k,jmod in product(range(19),range(3)):
        u=np.zeros((len(X),len(Y)),bool)
        for j in range(jmod,10,3):
            i=k-j
            if 0<=i<=9: u |= ((X>>i&1)!=0)[:,None]&((Y>>j&1)!=0)
        v[k,jmod]=u.all()
    return tuple((k+3,j) for k,j in zip(*np.nonzero(v)) if k<=14)

@lru_cache(None)
def quotient(r,c,external,fc):
    n=2*r+3
    # In the quotient by the SUM of the two direction spaces, the first
    # mark has image 0, the second has image v (0 or the first basis
    # vector). Avoiding 21 sets each indicated projected N_h^(j*v) to 0.
    forbidden=sorted({(h,j if external else 0) for h,j in fc if h<=n})
    if not forbidden: return "open"
    if c==0: return "full layer"
    if c==1:
        for a in range(n+1):
            for b in range(n-a+1):
                f=(a,b,n-a-b)
                if not any((i+j+k,(j-k)%3) in forbidden
                           for i,j,k in product(*(range(v+1) for v in f))):
                    return "open"
        return "cyclic quotient exact"
    # In F3[C3^c], sum_h N_h z^h =
    # sum_j (1+z)^(t-j) z^j U_j with U_0=1 and U_j in I^j.
    # A basis of I^j consists of prod_e (X^e-1)^b_e, 0<=b_e<=2,
    # sum b_e>=j. At targets 0,e1,2e1 their restrictions coincide
    # up to sign when b_1 is fixed. Test every available prefix size.
    for t in range(n+1):
        hits=[(h,z) for h,z in forbidden if h<=t]
        if not hits: continue
        cols=[(j,b) for j in range(1,min(2*c,t)+1)
              for b in range(3) if b+2*(c-1)>=j]
        rows=[[((comb(t-j,h-j) if h>=j else 0)*
                (comb(b,z)*(-1)**(b-z) if b>=z else 0))%3 for j,b in cols]+
              [(comb(t,h) if z==0 else 0)%3] for h,z in hits]
        if len(cols) in rr(rows)[1]: return "quotient group-ring"
    # A full set of residues suffices after finding a zero in C3^(c-1).
    # In particular h=9 is forced in length 2d+9<=17 by C9 marking.
    for h in range(3,n+1,3):
        targets={z for hh,z in forbidden if hh==h}
        if 0 in targets:
            if h==9 and 2*c+9<=min(n,17): return "nine marking"
            if c<=3 and h>=9 and h+2*c<=n: return "rank <=3 EGZ"
        if len(targets)==3:
            d=c-1
            if h==9 and 2*d+9<=min(n,17): return "line nine marking"
            if d<=3 and h>=9 and h+2*d<=n: return "line rank <=3 EGZ"
    return "open"

marks={3:rank3(),4:R4,**{a:big(a) for a in (5,6,7)}}
print("rank-three marks",marks[3],flush=True)
types=[(a,i,spectra(a,A)) for a,As in marks.items() for i,A in enumerate(As)]
signatures={}
for i,(a,ta,X) in enumerate(types):
    for b,tb,Y in types[i:]:
        signatures[a,ta,b,tb]=cells(X,Y) if 0 not in X and 0 not in Y else ()
for r in (6,7):
    results=Counter(); hard=Counter(); examples={}
    for (a,ta,b,tb),fc in signatures.items():
        if b>r: continue
        for d in range(b,min(r,a+b)+1):
            c=r-d
            for ext in range(1+int(c>0)):
                status=quotient(r,c,ext,fc)
                results[a,b,status]+=1
                if status=="open":
                    hard[a,b,d,ext]+=1
                    examples.setdefault((a,b,d,ext),(ta,tb,fc))
    print("rank",r,"universal split-cell placement signatures: (a,b), ruled out / total",
          [(a,b,sum(z for (x,y,k),z in results.items() if (x,y)==(a,b) and k!="open"),
            sum(z for (x,y,k),z in results.items() if (x,y)==(a,b)))
           for a,b in sorted({(x,y) for x,y,_ in results})],flush=True)
    print("low-rank unresolved grouped by (mark ranks,direction span,external)",
          {k:z for k,z in hard.items() if k[:2] in [(3,3),(3,4)]},
          "example",next((v for k,v in examples.items() if k[:2]==(3,3)),None),
          flush=True)
```
