```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
import multiprocessing as mp, time
import numpy as np
from scipy.spatial import HalfspaceIntersection

start=time.monotonic()
def lr(a,b,c,cap=2):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); count=0
    def visit(k):
        nonlocal count
        if k==len(cells): count+=1; return
        i,j=cells[k]; lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; grid[i][j]=t+1
            visit(k+1); used[t]-=1
            if count==cap: return
    visit(0); return count

H=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    L={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k])!=1: continue
                l=tuple(9-x for x in k[::-1])
                H.append(L[i]+L[j]+L[l])
                if i!=j: H.append(L[j]+L[i]+L[l])
H=np.array(H,dtype=np.int32)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in b) for b in B]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        k=x&-x; yield k.bit_length()-1; x^=k

def greedy(G,w):
    piv={}; total=0
    for i in np.argsort(-(G@w),kind="stable"):
        row=list(map(int,G[i]))
        for j,b in sorted(piv.items()):
            if row[j]:
                q=row[j]; z=b[j]; row=[z*u-q*v for u,v in zip(row,b)]
                h=gcd(*row)
                if h: row=[u//h for u in row]
        j=next((k for k,u in enumerate(row) if u),None)
        if j is not None:
            piv[j]=row; total+=int(G[i]@w)
        if len(piv)==len(w): break
    assert len(piv)==len(w)
    return total

def pilot(p):
    ts=time.monotonic()
    cols=np.array([7*k+j for k,m in enumerate(p) for j in range(7) if m>>j&1])
    d=len(cols); w=cols%7+1
    F=np.vstack((H[:,cols],np.eye(d,dtype=np.int32)))
    F=np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)
    ac=np.array([u+v for m in p for u,v in zip(B[m],B[m][1:])])
    assert (F@ac).min()>0
    # Use floating point ONLY to propose a vertex list. Check the entire
    # list by an independent exact face-lattice closure certificate below.
    A=np.column_stack((F[:,-1,None]-F[:,:-1],-F[:,-1]))
    V=HalfspaceIntersection(A,ac[:-1]/ac.sum()).intersections
    V=np.column_stack((V,1-V.sum(axis=1)))
    G=set()
    for x in V:
        f=[Fraction(float(z)).limit_denominator(10000) for z in x]
        den=lcm(*(q.denominator for q in f))
        if den>10**7 or sum(f)!=1 or min(f)<0:
            print(p,"rational reconstruction incomplete",flush=True); return
        v=tuple(int(q*den) for q in f)
        mult=8//gcd(8,sum(int(a)*b for a,b in zip(w,v)))
        G.add(tuple(mult*z for z in v))
    G=np.array(sorted(G),dtype=np.int64)
    assert np.all(G@w%8==0)
    allr=(1<<len(G))-1
    singles=set(1<<j for j in range(len(G)))
    def faceslots():
        candidates=set()
        for batch in np.array_split(F,max(1,(len(F)+63)//64)):
            sl=batch@G.T
            assert np.all(sl>=0)
            for v in sl==0:
                if np.count_nonzero(v)>=d-1: candidates.add(pack(v))
        return candidates
    def maximal(fs):
        out=[]
        for f in sorted(set(fs),key=int.bit_count,reverse=True):
            if not any(f&g==f for g in out): out.append(f)
        return out
    facets=maximal(f for f in faceslots() if f!=allr)
    print(p,"candidate rays",len(G),"supporting facets",len(facets),
          "proposal seconds",round(time.monotonic()-ts,2),flush=True)

    # Q = cone(G) is full dimensional (verified by greedy below).
    # All incidences are exact supporting hyperplanes of Q inherited from F.
    # A full-length flag forces the dimensions in that flag. For each
    # section face, every ridge of each listed facet must have TWO
    # listed facet neighbors. Induction from segments and connectedness of
    # the facet adjacency graph then prove no facet of Q is missing.
    # Consequently every facet of Q is imposed by F, so Q is the FULL cone.
    total=greedy(G,np.ones(d,dtype=np.int64))
    current={allr}; previous=None; sizes={d:1}
    for dim in range(d,1,-1):
        children={}
        nextlevel=set()
        for f in current:
            if dim==2:
                if f.bit_count()!=2:
                    print(p,"not a certified edge",flush=True); return
                ch=[1<<j for j in bits(f)]
            elif f.bit_count()==dim:
                # A simplex face still needs inherited supporting facets,
                # not just the abstract simplex subsets.
                ch=set(f&g for g in facets if (f&g).bit_count()==dim-1)
                if len(ch)!=dim:
                    print(p,"missing simplex support",flush=True); return
            else:
                ch=maximal(v for g in facets if (v:=f&g)!=f and v.bit_count()>=dim-1)
            if len(ch)<dim:
                print(p,"incomplete supporting faces at dimension",dim,flush=True); return
            children[f]=tuple(ch); nextlevel.update(ch)
        if previous is not None:
            for upper,fac in previous.items():
                counts=Counter(ridge for f in fac for ridge in children[f])
                if not counts or any(n!=2 for n in counts.values()):
                    print(p,"diamond closure failed at dimension",dim+1,flush=True); return
        previous=children; current=nextlevel; sizes[dim-1]=len(current)
        if len(current)>400000:
            print(p,"incidence budget; NOT certified",sorted(sizes.items()),flush=True); return
    assert current==singles
    bounds=[greedy(G,(cols//7==k).astype(np.int64)) for k in range(3)]
    print("CERTIFIED",p,"face numbers",sorted(sizes.items()),"primitive ray gap sums",
          sorted(Counter(map(int,G.sum(axis=1))).items()),"all minimal strict generators have",
          "total gap sum <=",total,"side widths <=",bounds,flush=True)
    # A verified complete set of ray residuals gives a separate, sometimes
    # sharper, bound: all minimal strict points lie outside the translates
    # of the strict region by EACH of these primitive rays.
    print("minimum-width bound",min(min(bounds),total//3),"seconds",round(time.monotonic()-ts,1),flush=True)

fork=mp.get_context("fork")
for p,secs in [((41,42,42),45),((21,42,42),40),((38,42,42),40),((69,77,91),45),
               ((35,78,107),40),((71,77,79),35)]:
    assert p in pats
    proc=fork.Process(target=pilot,args=(p,)); proc.start(); proc.join(secs)
    if proc.is_alive():
        proc.terminate(); proc.join()
        print(p,"time limit; no completion claim",flush=True)
    elif proc.exitcode:
        print(p,"worker stopped",proc.exitcode,"no completion claim",flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
