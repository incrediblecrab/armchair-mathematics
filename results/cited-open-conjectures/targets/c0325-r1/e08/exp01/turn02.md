```python
from pathlib import Path
import pickle, sys, time
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
import numpy as np

work = Path("sweep19_0ys2av_7")
sys.path.insert(0,str(work.resolve()))
from incidence import secants
levels = pickle.loads((work/"levels.pkl").read_bytes())
marked = pickle.loads((work/"marked.pkl").read_bytes())
groups = defaultdict(list)
for i,(G,A) in enumerate(marked):
    g = tuple(sorted(x.bit_count() for x in G))
    a = tuple(sorted(x.bit_count() for x in A))
    if max(g) <= 6 and len(a) >= 9:
        groups[g,a].append(i)
profiles = sorted(groups)
weights = np.array([len(groups[k]) for k in profiles],dtype=np.int64)
print("Profiles, structures after removing seven-point pencils and <9 off-lines:",
      len(groups), sum(weights), flush=True)

def pairs_count(I,J):
    return int(np.where(I==J,weights[I]*(weights[J]+1)//2,weights[I]*weights[J]).sum())
I,J = np.triu_indices(len(profiles))
def cut(mask, label):
    global I,J
    I,J = I[mask],J[mask]
    print(label,len(I),"profile pairs;",pairs_count(I,J),"structure pairs",flush=True)
longest = np.array([max(g) for g,a in profiles])
inc = np.array([sum(a) for g,a in profiles])
cut((longest[I]+longest[J]>2)&(inc[I]+inc[J]<=81),"Incidence budget + monochromatic secant through p")

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def f(h,method):
    if h<2: return 0
    if method=="M": return 3-h
    return 4 if h==2 else 3 if h==3 else 4*(4-h)
@lru_cache(None)
def extlines(q):
    return {tuple(sorted(x.bit_count() for x in secants(q,L))) for L in levels[q]}
@lru_cache(None)
def score_vector(N,method):
    base = 3 if method=="M" else 4*N
    F=[f(h,method) for h in range(N+1)]
    for h in range(2,N+1):
        if 2*h<=N+1: continue
        q=N-h
        lower = f(h,method)+h*q*f(2,method)+min(
            sum(min(f(j,method),f(j+1,method)-j*f(2,method)) for j in sizes)
            for sizes in extlines(q))
        if (method=="M" and h!=N) or (method=="H" and h<=N-3):
            lower=max(base,lower)
        F[h]-=lower-base
    return base,F

@lru_cache(None)
def contrib(r,b,z,method):
    N=r+b+z
    base,F=score_vector(N,method)
    def val(h): return F[h] if h<=N else 0
    W=C(9,r)*C(9,b)
    # Start with all 81 red-blue pairs ordinary, subtract those actually
    # consumed by off-p secants with an opposite-color owner.
    ordw=C(8,r-1)*C(8,b-1)*val(2)
    def one(s,u):
        gv=[sum(C(k,i)*C(9-k,s-i)*val(i+z) for i in range(k+1))*C(9,u)
            for k in range(10)]
        av=[sum(C(k,i)*C(9-k,s-i)*(C(8,u)*val(i)+C(8,u-1)*val(i+1))
                for i in range(k+1))-k*ordw for k in range(10)]
        return np.array([sum(gv[k] for k in g)+sum(av[k] for k in a)
                         for g,a in profiles],dtype=np.int64)
    return 81*ordw-base*W,one(r,b),one(b,r)
for method in ("M","H"):
    for r in range(9,-1,-1):
        for b in range(9,-1,-1):
            for z in (1,0):
                if r+b+z < (3 if method=="M" else 6): continue
                c,x,y=contrib(r,b,z,method)
                keep=c+x[I]+y[J]>=0
                I,J=I[keep],J[keep]
    print(method,"with exceptional samples:",len(I),"profile pairs;",pairs_count(I,J),"structure pairs",flush=True)

pp=list(zip(I.tolist(),J.tolist()))
(work/"profiles.pkl").write_bytes(pickle.dumps((dict(groups),profiles,pp)))
print("Largest pencil by structure pair multiplicity:")
c=Counter()
for i,j in pp:
    c[max(longest[i],longest[j])]+=int(weights[i]*(weights[j]+1)//2 if i==j else weights[i]*weights[j])
print(sorted(c.items()))
print("Largest surviving profile-block multiplicities:",
      sorted(((int(weights[i]*(weights[j]+1)//2 if i==j else weights[i]*weights[j]),i,j)
              for i,j in pp),reverse=True)[:12])
```
