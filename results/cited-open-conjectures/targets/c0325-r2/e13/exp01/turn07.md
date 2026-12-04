```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
from math import gcd

def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]

first = [
[16387,16396,16400,16416,16448,20352,28672,245,518,2057,266,1042,536,2082,4136,8258,1096,4226,4353,4672,5124,6160,8328,8464,8705,9248,10244,1025,260,288,544,320,2112],
[16387,16396,16432,16448,16768,17920,22528,24576,213,362,1030,521,4114,8216,2081,8228,10882,13569,772,1160,2320,3136,4256,4672,2052,4100,2056,4104,528,1040,544,1056,8256],
[16391,16408,16416,16448,20352,20480,24576,361,562,1108,2058,4108,145,2084,8258,12448,4354,4672,5121,6160,8464,8708,9224,10241,513,130,1026,132,260,136,520,1056,192,2112]
]

def linemap(V,n):
    L={}
    for v in V:
        for i,j in combinations(bits(v),2):
            assert (i,j) not in L
            L[i,j]=L[j,i]=v
    assert len(L)==n*(n-1)
    return L

def pappus(V,n):
    L=linemap(V,n)
    for X,Y in combinations([v for v in V if v.bit_count()>=3],2):
        for a,b,c in combinations(bits(X&~Y),3):
            for d,e,f in permutations(bits(Y&~X),3):
                u=L[a,e]&L[b,d]; v=L[a,f]&L[c,d]; w=L[b,f]&L[c,e]
                if u and v and w and u!=v and not L[u.bit_length()-1,v.bit_length()-1]&w:
                    return False
    return True

def chiro(V,n):
    L=linemap(V,n); var={}; nv=0; cnf=[]
    for a,b,c in combinations(range(n),3):
        val=0
        if not (L[a,b]>>c&1):
            nv+=1; val=nv
        for i,j,k in permutations((a,b,c)):
            var[i,j,k]=(-val if (int(i>j)+int(i>k)+int(j>k))%2 else val)
    # Independent reorientation of k makes [0,1,k] positive when nonzero.
    for k in range(2,n):
        if var[0,1,k]: cnf.append([var[0,1,k]])
   @lru_cache(None)
    def equal(x,y):
        nonlocal nv
        assert x>0 and y>0 and x!=y
        nv+=1; t=nv
        cnf.extend([[-t,-x,y],[-t,x,-y],[t,x,y],[t,-x,-y]])
        return t
    def prod(x,y):
        if not x or not y: return 0
        return (1 if x*y>0 else -1)*equal(*sorted((abs(x),abs(y))))
    for p in range(n):
        for a,b,c,d in combinations([i for i in range(n) if i!=p],4):
            ts=[prod(var[p,a,b],var[p,c,d]),-prod(var[p,a,c],var[p,b,d]),
                prod(var[p,a,d],var[p,b,c])]
            ts=[x for x in ts if x]
            if ts: cnf.extend([ts,[-x for x in ts]])
    with Solver(name='cadical195',bootstrap_with=cnf) as s:
        ok=s.solve()
    return ok,nv,len(cnf)

def complete_flats(P):
    def cross(a,b):
        u=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
        g=gcd(*u); assert g
        return tuple(v//g for v in u)
    V=set()
    for a,b in combinations(P,2):
        l=cross(a,b)
        V.add(sum(1<<i for i,u in enumerate(P) if sum(x*y for x,y in zip(l,u))==0))
    return sorted(V)

control=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]
realV=complete_flats(control)
assert chiro(realV,7)[0]
fano=[sum(1<<(x-1) for x in {a,b,a^b}) for a,b in combinations(range(1,8),2)]
assert not chiro(set(fano),7)[0]
print("chirotope controls: rational non-Fano SAT, binary Fano UNSAT",flush=True)

# The final b=7 case has two parallel classes of sizes 5 and 2 on each side.
# On the red grid, a blue line can witness at most two vertices, one in each
# thin row and in different thick columns. Exactly three witness twice.
# Encode each blue by the mask of its assigned red vertices (numbered 2*i+t).
G=[]
for p in permutations(range(5)):
    for flip in range(2):
        ep=[2*p[i]+(t^flip) for i in range(5) for t in range(2)]
        lm=tuple(p)+(5+flip,6-flip)
        gm={1<<i:1<<ep[i] for i in range(10)}
        for i,j in combinations(range(10),2): gm[(1<<i)|(1<<j)]=(1<<ep[i])|(1<<ep[j])
        G.append((gm,lm))
def norm(x,y):
    return tuple(sorted(x))+tuple(sorted(y))
reps=[]; seen=set()
for I in combinations(range(5),3):
    for J in permutations(range(5),3):
        if any(i==j for i,j in zip(I,J)): continue
        grp=tuple((1<<(2*i))|(1<<(2*j+1)) for i,j in zip(I,J))
        singles=tuple(1<<(2*i+t) for i in range(5) for t in range(2)
                      if i not in (J if t else I))
        # Thin blue has capacity exactly 2, so must get one size-two red crossing.
        for thin in combinations(singles,2):
            key=norm(grp+tuple(x for x in singles if x not in thin),thin)
            if key in seen: continue
            reps.append(key)
            for g,_ in G:
                seen.add(norm([g[x] for x in key[:5]],[g[x] for x in key[5:]]))
edges=[(1<<i)|(1<<(5+t)) for i in range(5) for t in range(2)]
surv=[]; counts=Counter()
for key in reps:
    wr=[next(j for j,k in enumerate(key) if k>>i&1) for i in range(10)]
    used=[0]*7
    for e,j in zip(edges,wr):
        for i in bits(e):
            assert not used[i]>>j&1
            used[i]|=1<<j
    autos=[]
    for g,lm in G:
        cols=tuple(g[x] for x in key)
        if norm(cols[:5],cols[5:])!=key: continue
        bm=[key.index(x) for x in cols]
        be=tuple(2*bm[i]+bm[5+t]-5 for i in range(5) for t in range(2))
        autos.append((lm,be))
    # A thin red must assign its unique missing pair to itself.
    wb=[-1]*10
    for i in (5,6):
        free=127^used[i]
        if free not in edges or wb[edges.index(free)]>=0: break
        wb[edges.index(free)]=i; used[i]|=free
    else:
        orbit=set()
        def visit():
            if -1 not in wb:
                if set(wb)!=set(range(7)): return
                if tuple(wb) in orbit:return
                for lm,be in autos:
                    image=[-1]*10
                    for k,i in enumerate(wb): image[be[k]]=lm[i]
                    orbit.add(tuple(image))
                counts["orbits"]+=1
                V=[16384|31,16384|96,16384|(31<<7),16384|(96<<7)]
                V.extend(e|(1<<(7+j)) for e,j in zip(edges,wr))
                V.extend((e<<7)|(1<<i) for e,i in zip(edges,wb))
                V.extend((1<<i)|(1<<(7+j)) for i in range(7) for j in range(7)
                         if not (used[i]>>j&1))
                if pappus(V,15): surv.append(V)
                return
            opts,k=min(([i for i in range(5) if not used[i]&edges[k]],k)
                       for k,j in enumerate(wb) if j<0) if False else min(
                (([i for i in range(5) if not used[i]&edges[k]],k)
                 for k,j in enumerate(wb) if j<0),key=lambda q:len(q[0]))
            for i in opts:
                wb[k]=i;used[i]^=edges[k]
                visit()
                used[i]^=edges[k];wb[k]=-1
        visit()
print("52/52: first-side orbits",len(reps),"complete orbits",counts["orbits"],
      "Pappus survivors",len(surv),flush=True)
assert counts["orbits"]==20 and len(surv)==2
for i,V in enumerate(first+surv):
    assert pappus(V,15)
    ok,nv,nc=chiro(V,15)
    print("b7 final diagram",i,"oriented signs",ok,"variables",nv,"clauses",nc,flush=True)
    if ok: print("flats",V,flush=True)
```
