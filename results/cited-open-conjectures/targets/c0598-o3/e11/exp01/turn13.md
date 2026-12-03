```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))

b1={}; b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    h=[0]*6
    for i,j in zip(p,p[1:]):h[i]|=1<<j;h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
def groups(u,cols,S):
    a=[u]
    for i in S:a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(v%(1<<(n-1)) for v in h[:-1]))
    T=old+tuple(v|(1<<(n-1)) for v in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))
def connected(h,A):
    v=A&-A
    while True:
        w=v
        for i in bits(v):w|=A&h[i]
        if w==v:return v==A
        v=w
def cycles(h):
    def dfs(P,unused):
        i=P[-1]
        cand=h[i]&unused
        if len(P)==5:
            for j in bits(cand&h[P[0]]):yield P+(j,)
        else:
            if len(P)>=2:cand &= ~h[P[0]]
            for j in bits(cand):
                yield from dfs(P+(j,),unused&~(1<<j)&~(h[i] if len(P)>1 else 0))
    for i in range(len(h)):
        yield from dfs((i,),((1<<len(h))-1)^(1<<i))

def solve(h,req):
    n=len(h);pm=(1<<n)-1;T=traces(h);nt=len(T);U=(1<<nt)-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S)
        if k not in b2[0] and k not in b2[1]:continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in b2[e].get(k,()):f[a]|=g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]):ok[e][i]&=~v
    N=list(h)+list(T)
    R=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1])))
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
    M=[{idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))} for c in C]
    full=(1<<(n+nt))-1;W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    required={(idx[c],r) for c,r in req}
    demands=[]; morphs=set()
    with Solver(name='g4') as s:
        put=s.add_clause; top=nt
        def var():
            nonlocal top
            top+=1
            return top
        sv=[{r:var() for r in bits(w)} for w in W]
        for j,r in required:put([sv[j][r]])
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-i-1,-j-1])
        for row in sv:
            put(list(row.values()))
            for r,v in row.items():
                if r>=n:put([-v,r-n+1])
        for B in cycles(h):
            assert all((h[v]&mask(B))==mask((B[(i+1)%6],B[(i-1)%6])) for i,v in enumerate(B))
            A=tuple(sorted(B[::2])); O=tuple(sorted(B[1::2]))
            ja,jo=idx[A],idx[O]; am,om=mask(A),mask(O)
            for r,v in sv[ja].items():
                if (N[r]&om).bit_count()==2:put([-v])
            root=idx[tuple(sorted(B[1:4]))]
            for x in range(n):
                if x in B or h[x]&(am|om)!=om:continue
                for y in range(n):
                    if y in B or not h[x]>>y&1:continue
                    ym=h[y]&(am|om)
                    if ym not in (0,am):continue
                    # The prior nine-pin exclusions apply under every embedding,
                    # not just the original labeling. The exclusion of 178
                    # (hence the singleton mask 242) is conditional on the log.
                    verts=B+(x,y)
                    c=(B[0],B[1],x) if ym==0 else (B[0],B[2],B[3])
                    j=idx[tuple(sorted(c))]
                    want=164 if ym==0 else 242
                    sm=mask(verts); wanted=mask(verts[k] for k in bits(want))
                    ant=tuple(sorted((sv[root][B[5]],sv[ja][x],sv[jo][y])))
                    d=W[j]&R[y]; good=0
                    for z in bits(d):
                        if z not in verts and N[z]&sm==wanted:good|=1<<z
                        else:put([-v for v in ant]+[-sv[j][z]])
                    if (ant,j,good) not in morphs:
                        morphs.add((ant,j,good))
                        put([-v for v in ant]+[sv[j][z] for z in bits(good)])
                        if {(root,B[5]),(ja,x),(jo,y)}<=required and not good&pm:
                            demands.append((C[j],good>>n))
        # Conditional on no connected dominating six-set. Also require a
        # neighbor for each isolated pin: actual extensions are connected.
        for i,a in enumerate(h):
            if a==0:
                put([j+1 for j in bits(cols[i])]);demands.append((None,cols[i]))
        for S in cb(range(n),6):
            A=mask(S)
            if not connected(h,A) or any(not (a|1<<i)&A for i,a in enumerate(h)):continue
            u=U
            for j in S:u &= ~cols[j]
            put([i+1 for i in bits(u)]);demands.append((None,u))
        for S in cb(range(n),5):
            A=mask(S); missed=mask(i for i,a in enumerate(h) if not (a|1<<i)&A)
            u=U
            for j in S:u &= ~cols[j]
            # Precompute components; the sixth vertex must see all of them.
            comps=[];rest=A
            while rest:
                v=rest&-rest
                while True:
                    w=v
                    for j in bits(v):w|=h[j]&rest
                    if v==w:break
                    v=w
                rest &= ~v;comps.append(v)
            for i,t in enumerate(T):
                if missed&~t or not all(t&p for p in comps):continue
                put([-i-1]+[z+1 for z in bits(u&ok[0][i])])
        for j,r in required:
            for d in M[j]:
                a=W[d]&R[r]
                if not a&pm:demands.append((C[d],a>>n))
        # All joint moves, encoded destination-first. Group equal reply sets.
        for d,row in enumerate(sv):
            aux={}
            for c in M[d]:
                if c==d:continue
                for r,v in sv[c].items():
                    a=W[d]&R[r]
                    w=aux.get(a)
                    if w is None:
                        if a.bit_count()==1:w=row[a.bit_length()-1]
                        else:
                            w=var();put([-w]+[row[z] for z in bits(a)])
                        aux[a]=w
                    put([-v,w])
        if not s.solve():return False,(),len(morphs)
        best=None; cache={}
        for tag,D in sorted(set(demands),key=lambda p:(p[1].bit_count(),p[0] or (),p[1]))[:40]:
            live=[]
            for i in bits(D):
                lit=sv[idx[tag]][n+i] if tag is not None else i+1
                if lit not in cache:cache[lit]=s.solve(assumptions=[lit])
                if cache[lit]:live.append(T[i])
                if best and len(live)>=len(best[1]):break
            else:
                if not best or len(live)<len(best[1]):best=(tag,tuple(live))
                if len(live)<=1:break
        return True,best,len(morphs)

for y,z,c in [(21,242,(0,2,3)),(0,164,(0,1,6))]:
    st=monotonic();h=add(add(add(cycle,42),64+y),z)
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7),(c,8)]
    stack=[(h,req,())]; counts=Counter(); frontier=[]
    while stack and monotonic()-st<113:
        h,q,trail=stack.pop()
        yes,b,k=solve(h,q)
        if not yes:
            counts["closed"]+=1
            print("closed",y,z,trail,"maps",k,flush=True)
            continue
        tag,opts=b;counts[len(trail),len(opts)]+=1
        print("split",y,z,trail,tag,opts,"maps",k,flush=True)
        if len(trail)>=5 or len(opts)>8:
            frontier.append(trail);continue
        for t in reversed(opts):
            q2=q+[(tag,len(h))] if tag is not None else q
            stack.append((add(h,t),q2,trail+(t,)))
    print("summary",y,z,dict(counts),"frontier",frontier,
          "pending",[(tr,[(c,r) for c,r in q if r>=9]) for h,q,tr in stack],
          "seconds",round(monotonic()-st,1),flush=True)
```
