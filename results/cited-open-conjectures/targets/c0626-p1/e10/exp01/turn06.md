```python
import itertools as it
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np

def vec(d):
    return np.arange(3**d)[:, None] // (3**np.arange(d)) % 3

def fourier_term(m, a, b, c):
    target = 2*(b+2*c) % 3
    n = sum(comb(a,m-j-k)*comb(b,j)*comb(c,k)
            for j in range(b+1) for k in range(c+1)
            if 0 <= m-j-k <= a and (j+2*k)%3 == target)
    return (3*n - comb(2*m,m))//2

# Classify failed central splits of 14 projected terms in rank three.
# Fourier inversion forces at least one of the five exceptional plane
# profiles. The 13+1 case fails automatically. Enumerate all others,
# allowing overlap between different ways of marking an exceptional plane.
V = vec(2)
P = 3**np.arange(2)
add = ((V[:,None,:]+V[None,:,:])%3) @ P
sub = ((V[:,None,:]-V[None,:,:])%3) @ P
GL = []
for a in it.product(range(3),repeat=4):
    pm = ((V @ np.array(a).reshape(2,2))%3) @ P
    if len(set(pm.tolist())) == 9:
        GL.append(pm)
AG = np.unique(np.concatenate([add[pm] for pm in GL],axis=1).T,axis=0)
assert len(AG)==432

@lru_cache(None)
def profiles(n, linear):
    perms = AG if linear else add
    seen = set()
    out = []
    for S in it.combinations_with_replacement(range(9),n):
        if S in seen: continue
        seen.update(map(tuple,np.sort(perms[:,list(S)],axis=1).tolist()))
        out.append(S)
    return out

@lru_cache(None)
def dp(S):
    h = np.zeros((len(S)+1,9),dtype=bool)
    h[0,0]=True
    for x in S:
        h[1:] |= h[:-1,sub[:,x]]
    return h

def balanced(A,B,C):
    # The target in each coordinate is half the total, not necessarily zero.
    t = int(((2*V[list(A+B+C)].sum(0))%3) @ P)
    height = 2*(len(B)+2*len(C))%3
    da,db,dc = dp(A),dp(B),dp(C)
    for k in range(len(C)+1):
        for j in range((height-2*k)%3,len(B)+1,3):
            i = 7-k-j
            if 0<=i<=len(A):
                for z in np.flatnonzero(dc[k]):
                    if np.any(da[i] & db[j,sub[sub[t,z]]]):
                        return True
    return False

V3 = vec(3)
p3 = 3**np.arange(3)
rep = [x for x in range(1,27) if x < int(((-V3[x])%3) @ p3)]
forms = (V3[rep] @ V3.T)%3
exceptional = [(a,b,14-a-b) for a in range(15) for b in range(a+1)
               if 0<=14-a-b<=b and 26*fourier_term(7,a,b,14-a-b)<=-comb(14,7)]
print("necessary exceptional plane profiles",exceptional,flush=True)
for a,b,c in exceptional:
    if a==13: continue
    tally=Counter(); ex={}
    Aset=profiles(a,True)
    Bset=profiles(b,False)
    Cset=list(it.combinations_with_replacement(range(9),c))
    for A,B,C in it.product(Aset,Bset,Cset):
        if balanced(A,B,C): continue
        seq=A+tuple(x+9 for x in B)+tuple(x+18 for x in C)
        fv=forms[:,seq]
        plane=np.sort(np.stack([(fv==i).sum(1) for i in range(3)],axis=1),axis=1)
        if np.any(plane[:,2]==13):
            key=("13 in a plane",)
        else:
            # Distinguish failures of affine dimension two from genuine
            # rank-three obstructions; record every exceptional direction.
            sig=tuple(sorted(tuple(map(int,row[::-1])) for row in plane
                             if tuple(row[::-1]) in exceptional))
            h=np.bincount(seq,minlength=27)
            maxline=max(int(h[x]+h[y]+h[int(((-V3[x]-V3[y])%3) @ p3)])
                        for x,y in it.combinations(set(seq),2)) if len(set(seq))>1 else 14
            key=(int(plane[:,2].max()),maxline,sig)
        tally[key]+=1
        ex.setdefault(key,seq)
    print("marked plane", (a,b,c),"marked profiles tested",len(Aset)*len(Bset)*len(Cset),
          "failures",sum(tally.values()),"with global 13-plane",tally[("13 in a plane",)],
          "remaining by (max plane,max line)",
          dict(Counter({k:sum(n for key,n in tally.items() if key[:2]==k)
                        for k in set(key[:2] for key in tally if len(key)>1)})),flush=True)
    most=sorted(((n,key) for key,n in tally.items() if len(key)>1),reverse=True)[:5]
    print("non-13 examples",[(key,n,ex[key]) for n,key in most],flush=True)

# Whole-sequence Fourier check: total zero forces all three populations
# congruent mod 3. Report the necessary hyperplane concentration for N15=0.
terms={}
for a in range(31):
    for b in range(a+1):
        c=30-a-b
        if not 0<=c<=b or (b+2*c)%3: continue
        terms[a,b,c]=fourier_term(15,a,b,c)
print("necessary scalar profiles of T by Fourier averaging in rank seven",
      {k:v for k,v in terms.items() if 2186*v<=-comb(30,15)},flush=True)
```
