```python
from itertools import product
from collections import Counter, defaultdict

# Extract exact local supports for a strict witness on the two forcing
# sectors. The hub is 0; by permuting colors the fan's excluded color is
# either 0 or 1. For a seam vertex keep its actual neighborhood mask on
# this side of the seam. No seam test is imposed in isolation.
def sector(t):
    txt=["065 076 017 167 126 236 346 486 458 568",
         "065 076 017 167 126 286 258 235 345 568"][t//2]
    p=(0,5,4,3,2,1,6,7,8) if t&1 else tuple(range(9))
    F=[tuple(p[int(x)] for x in z) for z in txt.split()]
    N=[set() for _ in range(9)]
    for a,b,c in F:
        N[a].update((b,c)); N[b].update((a,c)); N[c].update((a,b))
    return N
def supports(t,flags,ex):
    N=sector(t)
    ret=set(); ns=0
    A=[-1]*9; A[0]=0
    order=(6,7,1,5,2,4,3,8)
    def dfs(j):
        nonlocal ns
        if j==len(order):
            M=[sum(1<<c for c in {A[u] for u in ns}) for ns in N]
            if any(M[v].bit_count()<min(3,len(N[v])) for v in (6,7,8)): return
            if not flags[1] and M[3].bit_count()<min(3,len(N[3])): return
            ns+=1
            L=(A[1],A[2],M[1],M[2])
            R=(A[5],A[4],M[5],M[4])
            ret.add((L,R,M[0]))
            return
        v=order[j]
        for c in range(4):
            if 2<=v<=4 and flags[v-2] and c==ex: continue
            if any(A[u]==c for u in N[v]): continue
            A[v]=c; dfs(j+1); A[v]=-1
    dfs(0)
    return ret,ns
def compat(r,l,on):
    return r[:2]==l[:2] and (r[2]|l[2]).bit_count()>=3 and (on or (r[3]|l[3]).bit_count()>=3)

for ex in (0,1):
    T={(t,f):supports(t,f,ex)[0] for t in range(4) for f in product(range(2),repeat=3)}
    Q=sorted({r for rows in T.values() for l,r,h in rows})
    bits={r:1<<i for i,r in enumerate(Q)}
    print("excluded",ex,"seam states",len(Q),"local assignments (000,111)",
          [(supports(t,(0,0,0),ex)[1],supports(t,(1,1,1),ex)[1]) for t in range(4)])
    # Try a deliberately stronger sufficient test: require the hub's
    # threshold inside each sector. Count single-letter and double-letter
    # cyclic starting states, including cases with very few supports.
    for hub in (False,True):
        matrices={}
        for (t,f),rows in T.items():
            mat=[]
            for q in Q:
                out={r for l,r,h in rows if compat(q,l,f[0]) and
                     (not hub or h.bit_count()>=3)}
                mat.append(sum(bits[r] for r in out))
            matrices[t,f]=tuple(mat)
        print("every sector locally covers hub",hub,
              "matrix row-support range",min(sum(bool(v) for v in A) for A in matrices.values()),
              max(sum(bool(v) for v in A) for A in matrices.values()),
              "nonempty matrices",sum(any(A) for A in matrices.values()))
        for f in ((0,0,0),(1,1,1)):
            for length in (1,2,3):
                common=(1<<len(Q))-1
                minstarts=len(Q); fails=0
                for word in product(range(4),repeat=length):
                    starts=0
                    for i in range(len(Q)):
                        z=1<<i
                        for t in word:
                            a=matrices[t,f]; v=0
                            while z:
                                b=z&-z; z-=b
                                v|=a[b.bit_length()-1]
                            z=v
                        if z>>i&1: starts|=1<<i
                    common &= starts
                    minstarts=min(minstarts,starts.bit_count())
                    fails+=not starts
                print("flag",f[0],"length",length,"min cyclic starts",minstarts,
                      "intersection",common.bit_count(),"no return",fails)
```
