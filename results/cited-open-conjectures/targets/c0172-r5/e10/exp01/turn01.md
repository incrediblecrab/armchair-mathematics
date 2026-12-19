```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="joint_seam_"))
src = r'''
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

def tri(a,b,c):
    return tuple(sorted((a,b,c)))

@lru_cache(None)
def fillings(P,I):
    # The root edge joins the last and first vertices of the fixed boundary.
    if len(P)==2:
        return ((),) if not I else ()
    u,v=P[0],P[-1]
    out=[]
    for h in range(1,len(P)-1):
        f=tri(u,v,P[h])
        for bits in range(1<<len(I)):
            L=tuple(x for j,x in enumerate(I) if bits>>j&1)
            R=tuple(x for x in I if x not in L)
            for A in fillings(P[:h+1],L):
                for B in fillings(P[h:],R):
                    out.append(tuple(sorted(A+B+(f,))))
    for x in I:
        f=tri(u,v,x)
        for A in fillings(P+(x,),tuple(y for y in I if y!=x)):
            if not any(u in g and v in g for g in A):
                out.append(tuple(sorted(A+(f,))))
    return tuple(out)

@lru_cache(None)
def cores(b,t):
    assert 0<=t<=2
    raw=fillings(tuple(range(b)),tuple(range(b,b+t)))
    assert len(raw)==len(set(raw))
    if t<2:
        return raw
    def swap(x):
        return 2*b+1-x if x>=b else x
    return tuple(F for F in raw if F<=tuple(sorted(tri(*(swap(x) for x in f)) for f in F)))

def skeletons(k,limit):
    for r in range(1,limit+1):
        for t in range(limit-r+1):
            b=k+r
            for F in cores(b,t):
                yield b,b+t,F

def chords(k,F):
    E={tuple(e) for f in F for e in combinations(f,2)}
    return sum(1<<i for i,e in enumerate(combinations(range(k),2))
               if e[1]!=e[0]+1 and e in E)

def free(k,j,F):
    return [h for h,f in enumerate(F) if j not in f and j+1 not in f]

def nmarks(k,j,b,F):
    H=free(k,j,F)
    # Inclusion-exclusion: at least one off-path boundary vertex is unmarked.
    return sum((-1)**(s+1)*(1<<sum(not set(S).intersection(F[h]) for h in H))
               for s in range(1,b-k+1) for S in combinations(range(k,b),s))

def markings(k,j,b,F):
    H=free(k,j,F)
    for bits in range(1<<len(H)):
        M=tuple(h for i,h in enumerate(H) if bits>>i&1)
        if any(all(v not in F[h] for h in M) for v in range(k,b)):
            yield M

def census(k,j,limit):
    C=Counter()
    nc=0
    for b,n,F in skeletons(k,limit):
        nc+=1
        C[chords(k,F)]+=nmarks(k,j,b,F)
    ordered=sum(a*b for p,a in C.items() for q,b in C.items() if not p&q)
    return nc,sum(C.values()),len(C),ordered

@lru_cache(None)
def traces(k):
    return tuple(p for p in product(range(4),repeat=k) if p[0]==0
                 and all(p[i]<=1+max(p[:i]) for i in range(1,k)))

def edges(F):
    return {e for f in F for e in combinations(f,2)}

def adj(n,F):
    N=[set() for _ in range(n)]
    for x,y in edges(F):
        N[x].add(y)
        N[y].add(x)
    return N

def table(k,n,F,M):
    N=adj(n,F)
    inc=[[h for h in M if v in F[h]] for v in range(n)]
    degree=tuple(len(N[v])+len(inc[v]) for v in range(n))
    T={}
    for p in traces(k):
        rows=set()
        # All named off-path colors, including all permutations fixing p.
        for q in product(range(4),repeat=n-k):
            a=p+q
            tip={}
            for h in M:
                x,y,z=(a[v] for v in F[h])
                if x==y or y==z or z==x:
                    break
                tip[h]=6-x-y-z
            else:
                row=0
                for v in range(n-1,-1,-1):
                    mask=0
                    for w in N[v]:
                        mask |= 1<<a[w]
                    for h in inc[v]:
                        mask |= 1<<tip[h]
                    if v>=k:
                        if mask.bit_count()<min(3,degree[v]):
                            break
                    else:
                        row=(row<<4)|mask
                else:
                    rows.add(row)
        top=[]
        for x in sorted(rows,key=int.bit_count,reverse=True):
            if not any((x|y)==y for y in top):
                top.append(x)
        if top:
            T[p]=tuple(top)
    return degree[:k],T

def join(k,A,B):
    da,ta=A
    db,tb=B
    need=tuple(min(3,da[i]+db[i]-(1 if i in (0,k-1) else 2)) for i in range(k))
    seen=False
    for p,aa in ta.items():
        if p not in tb:
            continue
        seen=True
        for x in aa:
            for y in tb[p]:
                z=x|y
                if all(((z>>(4*i))&15).bit_count()>=d for i,d in enumerate(need)):
                    return 2
    return int(seen)  # 0: no common trace; 1: common trace but no joint witness.

def small(k,j,limit):
    sides=[]
    for b,n,F in skeletons(k,limit):
        H=chords(k,F)
        ms=list(markings(k,j,b,F))
        assert len(ms)==nmarks(k,j,b,F)
        for M in ms:
            sides.append((H,table(k,n,F,M),(b,n,F,M)))
    counts=[0,0,0]
    for i,(h,A,sa) in enumerate(sides):
        for jj in range(i+1):
            g,B,sb=sides[jj]
            if h&g:  # an extra seam chord would occur twice
                continue
            status=join(k,A,B)
            counts[status]+=1
            if status!=2:
                print("EMPTY JOIN",k,j,status,sa,sb,flush=True)
                return
    print("exact joins: k,j,max_off,sides,unordered[no_trace,empty_joint,witness]",
          k,j,limit,len(sides),counts,flush=True)
'''
(work/"seam.py").write_text(src)
print("private module directory:", work, flush=True)
import sys
sys.path.insert(0,str(work))
import seam
for k in (4,5,6):
    for j in range(1,k-2):
        print("census k,j, (cores, eligible marked sides, chord classes, simple ordered pairs):",
              k,j,seam.census(k,j,3),flush=True)
for k,j,limit in [(4,1,2),(5,1,1),(6,2,1)]:
    seam.small(k,j,limit)
```
